module

public import Durer.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Count

public section

/-!
# Generic Exact-Integer Polytope & Quality Verification Engine

Provides reusable, kernel-decidable (`decide +kernel`) machinery for verifying that an
exact-integer triangulated mesh defines a strictly convex triangulated polyhedron
(`IsTriangulatedPolytope`), identifying its `faces` and face count, constructing connected
developments (`IsDevelopment ∧ IsConnected`) from dual-graph connectivity, and certifying
quantitative shape predicates (`IsRationalPolytope`, `MinVertexDegreeGE`, `MaxFaceAngleLT`,
`MinFaceAngleGE`, `MinEdgeRatioGE`, `IsCap`, `TiltLT`).
-/

namespace Durer

/-! ## 1. Pure Kernel Utilities (`BitTree`, Merge Sort, Sorted Checks) -/

lemma convex_comb_le {a b u v c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : u ≤ c) (hv : v ≤ c) : a * u + b * v ≤ c := by
  calc a * u + b * v ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
    _ = (a + b) * c := by ring
    _ = c := by rw [hab, one_mul]

lemma convex_comb_ge {a b u v c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : c ≤ u) (hv : c ≤ v) : c ≤ a * u + b * v := by
  calc c = (a + b) * c := by rw [hab, one_mul]
    _ = a * c + b * c := by ring
    _ ≤ a * u + b * v :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)

lemma convex_comb_eq_left {a b u v c : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hu : u ≤ c) (hv : v ≤ c) (heq : a * u + b * v = c) : u = c := by
  by_contra hne
  have hlt : u < c := lt_of_le_of_ne hu hne
  have h1 : a * u < a * c := mul_lt_mul_of_pos_left hlt ha
  have h2 : b * v ≤ b * c := mul_le_mul_of_nonneg_left hv (le_of_lt hb)
  have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith

lemma list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

lemma list_sum_map_le {α : Type*} (f g : α → ℝ) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := list_sum_map_le f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    linarith

lemma list_sum_map_lt {α : Type*} (f g : α → ℝ) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → (∃ x ∈ l, f x < g x) →
      (l.map f).sum < (l.map g).sum
  | [], _, ⟨_, hm, _⟩ => by cases hm
  | x :: xs, hle, ⟨y, hy, hlt⟩ => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hy with rfl | hy'
    · have hrest := list_sum_map_le f g xs (fun z hz => hle z (List.mem_cons_of_mem _ hz))
      linarith
    · have hx := hle x (List.mem_cons_self ..)
      have hrest := list_sum_map_lt f g xs (fun z hz => hle z (List.mem_cons_of_mem _ hz))
        ⟨y, hy', hlt⟩
      linarith

/-- Binary tree indexed by the bit representation of `ℕ`, giving `O(log n)` lookup in the kernel. -/
inductive BitTree (α : Type) where
  | empty : BitTree α
  | node : α → BitTree α → BitTree α → BitTree α

/-- Split a list into its even-indexed and odd-indexed elements. -/
@[expose] def splitParity {α : Type} : List α → List α × List α
  | [] => ([], [])
  | x :: xs =>
    let (a, b) := splitParity xs
    (x :: b, a)

theorem splitParity_length_fst_le {α : Type} : ∀ l : List α, (splitParity l).1.length ≤ l.length
  | [] => Nat.le_refl 0
  | [_] => Nat.le_refl 1
  | _ :: _ :: xs => by
    simp only [splitParity, List.length_cons]
    have h := splitParity_length_fst_le xs
    omega

theorem splitParity_length_snd_le {α : Type} : ∀ l : List α, (splitParity l).2.length ≤ l.length
  | [] => Nat.le_refl 0
  | [_] => Nat.zero_le 1
  | _ :: _ :: xs => by
    simp only [splitParity, List.length_cons]
    have h := splitParity_length_snd_le xs
    omega

theorem splitParity_getD_fst {α : Type} (d : α) :
    ∀ (l : List α) (k : ℕ), (splitParity l).1.getD k d = l.getD (2 * k) d
  | [], _ => by simp [splitParity]
  | x :: xs, 0 => by simp [splitParity]
  | _ :: xs, k + 1 => by
    cases xs with
    | nil => simp [splitParity]
    | cons y ys =>
      have ih := splitParity_getD_fst d ys k
      simpa [splitParity, Nat.mul_add] using ih

theorem splitParity_getD_snd {α : Type} (d : α) :
    ∀ (l : List α) (k : ℕ), (splitParity l).2.getD k d = l.getD (2 * k + 1) d
  | [], _ => by simp [splitParity]
  | [_], _ => by simp [splitParity]
  | _ :: y :: ys, 0 => by simp [splitParity]
  | _ :: _ :: ys, k + 1 => by
    have ih := splitParity_getD_snd d ys k
    simpa [splitParity, Nat.mul_add] using ih

/-- Build a `BitTree` from a list using explicit structural fuel (zero `WellFounded.fix` for
fast kernel reduction in `decide +kernel`). -/
@[expose] def BitTree.ofListFuel {α : Type} : ℕ → List α → BitTree α
  | 0, _ => .empty
  | _, [] => .empty
  | fuel + 1, x :: xs =>
    let p := splitParity xs
    .node x (BitTree.ofListFuel fuel p.1) (BitTree.ofListFuel fuel p.2)

/-- Build a `BitTree` from a list in `O(n log n)` structural kernel steps. -/
@[expose] def BitTree.ofList {α : Type} (l : List α) : BitTree α :=
  BitTree.ofListFuel l.length l

/-- `O(log n)` indexed lookup in a `BitTree`. -/
@[expose] def BitTree.getD {α : Type} : BitTree α → ℕ → α → α
  | .empty, _, d => d
  | .node x _ _, 0, _ => x
  | .node _ l r, n + 1, d =>
    if n % 2 = 0 then l.getD (n / 2) d else r.getD (n / 2) d

theorem BitTree.getD_ofListFuel {α : Type} (d : α) :
    ∀ (fuel : ℕ) (l : List α) (_ : l.length ≤ fuel) (i : ℕ),
      (BitTree.ofListFuel fuel l).getD i d = l.getD i d
  | 0, [], _, i => by simp [BitTree.ofListFuel, BitTree.getD]
  | 0, _ :: _, hlen, _ => by simp at hlen
  | fuel + 1, [], _, i => by simp [BitTree.ofListFuel, BitTree.getD]
  | fuel + 1, x :: xs, _, 0 => by simp [BitTree.ofListFuel, BitTree.getD]
  | fuel + 1, x :: xs, hlen, n + 1 => by
    simp only [BitTree.ofListFuel, BitTree.getD]
    have h1 : (splitParity xs).1.length ≤ fuel := by
      have := splitParity_length_fst_le xs
      simp only [List.length_cons] at hlen; omega
    have h2 : (splitParity xs).2.length ≤ fuel := by
      have := splitParity_length_snd_le xs
      simp only [List.length_cons] at hlen; omega
    by_cases hpar : n % 2 = 0
    · simp only [hpar, ↓reduceIte]
      rw [BitTree.getD_ofListFuel d fuel (splitParity xs).1 h1 (n / 2), splitParity_getD_fst]
      have hn : 2 * (n / 2) = n := by omega
      simp [hn]
    · simp only [hpar, ↓reduceIte]
      rw [BitTree.getD_ofListFuel d fuel (splitParity xs).2 h2 (n / 2), splitParity_getD_snd]
      have hn : 2 * (n / 2) + 1 = n := by omega
      simp [hn]

theorem BitTree.getD_ofList {α : Type} (d : α) (l : List α) (i : ℕ) :
    (BitTree.ofList l).getD i d = l.getD i d :=
  BitTree.getD_ofListFuel d l.length l (Nat.le_refl _) i

/-- Structurally recursive merge of two lists with explicit fuel (100% `@[expose]` for
`decide +kernel` across Lean 4.35 modules). -/
@[expose] def mmergeFuel {α : Type} (le : α → α → Bool) : ℕ → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if le x y then x :: mmergeFuel le fuel xs (y :: ys)
    else y :: mmergeFuel le fuel (x :: xs) ys

@[expose] def mmerge {α : Type} (le : α → α → Bool) (xs ys : List α) : List α :=
  mmergeFuel le (xs.length + ys.length) xs ys

theorem mmergeFuel_perm {α : Type} (le : α → α → Bool) :
    ∀ (fuel : ℕ) (xs ys : List α), (mmergeFuel le fuel xs ys).Perm (xs ++ ys)
  | 0, _, _ => List.Perm.refl _
  | _ + 1, [], ys => by simp [mmergeFuel]
  | _ + 1, x :: xs, [] => by simp [mmergeFuel]
  | fuel + 1, x :: xs, y :: ys => by
    unfold mmergeFuel
    split_ifs
    · exact (mmergeFuel_perm le fuel xs (y :: ys)).cons x
    · have h1 := (mmergeFuel_perm le fuel (x :: xs) ys).cons y
      have h2 : (y :: ((x :: xs) ++ ys)).Perm ((x :: xs) ++ (y :: ys)) := by
        simpa [List.cons_append] using
          (List.perm_middle (l₁ := x :: xs) (l₂ := ys) (a := y)).symm
      exact h1.trans h2

theorem mmerge_perm {α : Type} (le : α → α → Bool) (xs ys : List α) :
    (mmerge le xs ys).Perm (xs ++ ys) :=
  mmergeFuel_perm le (xs.length + ys.length) xs ys

/-- Merge adjacent pairs of sorted runs (structural recursion). -/
@[expose] def mergePairs {α : Type} (le : α → α → Bool) : List (List α) → List (List α)
  | [] => []
  | [xs] => [xs]
  | xs :: ys :: rest => mmerge le xs ys :: mergePairs le rest

theorem mergePairs_perm {α : Type} (le : α → α → Bool) :
    ∀ runs : List (List α), (mergePairs le runs).flatten.Perm runs.flatten
  | [] => by simp [mergePairs]
  | [xs] => by simp [mergePairs]
  | xs :: ys :: rest => by
    simp only [mergePairs, List.flatten_cons, ← List.append_assoc]
    exact (mmerge_perm le xs ys).append (mergePairs_perm le rest)

/-- Bottom-up merge pass with explicit structural fuel. -/
@[expose] def mergeAllFuel {α : Type} (le : α → α → Bool) : ℕ → List (List α) → List α
  | _, [] => []
  | _, [xs] => xs
  | 0, runs => runs.flatten
  | fuel + 1, runs => mergeAllFuel le fuel (mergePairs le runs)

theorem mergeAllFuel_perm {α : Type} (le : α → α → Bool) :
    ∀ (fuel : ℕ) (runs : List (List α)), (mergeAllFuel le fuel runs).Perm runs.flatten
  | 0, [] => by simp [mergeAllFuel]
  | 0, [xs] => by simp [mergeAllFuel]
  | 0, _ :: _ :: _ => List.Perm.refl _
  | fuel + 1, [] => by simp [mergeAllFuel]
  | fuel + 1, [xs] => by simp [mergeAllFuel]
  | fuel + 1, xs :: ys :: rest => by
    simp only [mergeAllFuel]
    exact (mergeAllFuel_perm le fuel (mergePairs le (xs :: ys :: rest))).trans
      (mergePairs_perm le (xs :: ys :: rest))

/-- Pure structurally recursive bottom-up merge sort in `O(n log n)` kernel steps,
preserving `List.Perm` and reducing natively inside `decide +kernel`. -/
@[expose] def msort {α : Type} (le : α → α → Bool) (l : List α) : List α :=
  mergeAllFuel le l.length (l.map fun x => [x])

theorem msort_perm {α : Type} (le : α → α → Bool) (l : List α) : (msort le l).Perm l := by
  have hflat : (l.map fun x => [x]).flatten = l := by
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih]
  simpa [msort, hflat] using mergeAllFuel_perm le l.length (l.map fun x => [x])

/-- Check that consecutive elements satisfy `lt a b = true`. -/
@[expose] def isStrictlySorted {α : Type} (lt : α → α → Bool) : List α → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => lt a b && isStrictlySorted lt (b :: rest)

theorem pairwise_of_isStrictlySorted {α : Type} (lt : α → α → Bool)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true) :
    ∀ l : List α, isStrictlySorted lt l = true → l.Pairwise (fun a b => lt a b = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictlySorted, Bool.and_eq_true] at h
    have ih := pairwise_of_isStrictlySorted lt htrans (b :: rest) h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨?_, List.pairwise_cons.mpr ih⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact h.1
    · exact htrans a b c h.1 (ih.1 c hc')

theorem nodup_of_isStrictlySorted {α : Type} (lt : α → α → Bool)
    (hirrefl : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (l : List α) (h : isStrictlySorted lt l = true) : l.Nodup := by
  have hp := pairwise_of_isStrictlySorted lt htrans l h
  refine hp.imp ?_
  intro a b hab hEq
  subst hEq
  simp [hirrefl a] at hab

/-- Check on a sorted list of `ℕ` that every `k ∈ [cur, cur + rem)` appears at least `d` times. -/
@[expose] def checkSortedRunsGE (d : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, 0, _ => true
  | cur, rem + 1, l =>
    let rest := l.dropWhile (fun x => decide (x < cur))
    let cnt := (rest.takeWhile (fun x => x == cur)).length
    decide (d ≤ cnt) && checkSortedRunsGE d (cur + 1) rem (rest.dropWhile (fun x => x == cur))

theorem length_takeWhile_le_count {α : Type} [BEq α] [LawfulBEq α] (a : α) :
    ∀ l : List α, (l.takeWhile (fun x => x == a)).length ≤ l.count a
  | [] => Nat.le_refl 0
  | x :: xs => by
    by_cases hx : x = a
    · subst hx
      simp [List.takeWhile, List.count_cons_self]
      exact length_takeWhile_le_count x xs
    · have hbeq : (x == a) = false := beq_false_of_ne hx
      simp [List.takeWhile, hbeq]

theorem count_dropWhile_le {α : Type} [BEq α] (p : α → Bool) (a : α) :
    ∀ l : List α, (l.dropWhile p).count a ≤ l.count a
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.dropWhile]
    split
    · exact Nat.le_trans (count_dropWhile_le p a xs) (by simp [List.count_cons])
    · exact Nat.le_refl _

theorem checkSortedRunsGE_spec (d : ℕ) :
    ∀ (rem cur : ℕ) (l : List ℕ),
      checkSortedRunsGE d cur rem l = true →
      ∀ v, cur ≤ v → v < cur + rem → d ≤ l.count v
  | 0, cur, _, _, v, h1, h2 => by omega
  | rem + 1, cur, l, h, v, h1, h2 => by
    simp only [checkSortedRunsGE, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hv : v = cur
    · subst hv
      have hle1 := length_takeWhile_le_count v (l.dropWhile (fun x => decide (x < v)))
      have hle2 := count_dropWhile_le (fun x => decide (x < v)) v l
      omega
    · have ih := checkSortedRunsGE_spec d rem (cur + 1)
        ((l.dropWhile (fun x => decide (x < cur))).dropWhile (fun x => x == cur))
        h.2 v (by omega) (by omega)
      have hle1 := count_dropWhile_le (fun x => x == cur) v
        (l.dropWhile (fun x => decide (x < cur)))
      have hle2 := count_dropWhile_le (fun x => decide (x < cur)) v l
      omega

/-! ## 2. Exact-Integer 3D Geometry and `IntMesh` -/

/-- Exact integer 3D vector. -/
abbrev Vec3Z : Type := ℤ × ℤ × ℤ

@[expose] def subZ (u v : Vec3Z) : Vec3Z :=
  (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)

@[expose] def addZ (u v : Vec3Z) : Vec3Z :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

@[expose] def dotZ (u v : Vec3Z) : ℤ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

@[expose] def crossZ (u v : Vec3Z) : Vec3Z :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

@[expose] def normSqZ (u : Vec3Z) : ℤ := dotZ u u

@[expose] def distSqZ (u v : Vec3Z) : ℤ := normSqZ (subZ u v)

@[expose] def faceNormalZ (pa pb pc : Vec3Z) : Vec3Z :=
  crossZ (subZ pb pa) (subZ pc pa)

@[expose] def ltVec3Z (u v : Vec3Z) : Bool :=
  decide (u.1 < v.1) || (u.1 == v.1 && (decide (u.2.1 < v.2.1) ||
    (u.2.1 == v.2.1 && decide (u.2.2 < v.2.2))))

@[expose] def leVec3Z (u v : Vec3Z) : Bool :=
  ltVec3Z u v || u == v

theorem ltVec3Z_irrefl (u : Vec3Z) : ltVec3Z u u = false := by
  simp [ltVec3Z]

theorem ltVec3Z_trans (a b c : Vec3Z)
    (hab : ltVec3Z a b = true) (hbc : ltVec3Z b c = true) : ltVec3Z a c = true := by
  simp only [ltVec3Z, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab hbc ⊢
  rcases hab with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩ <;> rcases hbc with g1 | ⟨f1, g2 | ⟨f2, g3⟩⟩ <;> omega

@[expose] def ltPairNat (a b : ℕ × ℕ) : Bool :=
  decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 < b.2))

@[expose] def lePairNat (a b : ℕ × ℕ) : Bool :=
  ltPairNat a b || a == b

theorem ltPairNat_irrefl (a : ℕ × ℕ) : ltPairNat a a = false := by
  simp [ltPairNat]

theorem ltPairNat_trans (a b c : ℕ × ℕ)
    (hab : ltPairNat a b = true) (hbc : ltPairNat b c = true) : ltPairNat a c = true := by
  simp only [ltPairNat, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab hbc ⊢
  rcases hab with h1 | ⟨e1, h2⟩ <;> rcases hbc with g1 | ⟨f1, g2⟩ <;> omega

/-- An exact-integer triangulated polyhedron with rational coordinates `verts[i] / scale`,
an interior witness `q0 / scale`, and oriented CCW outward triangles `tris`. -/
structure IntMesh where
  scale : ℕ
  hscale : 0 < scale
  verts : List Vec3Z
  q0 : Vec3Z
  tris : List (ℕ × ℕ × ℕ)

/-- Convert an integer 3D vector to `E3` without scaling. -/
@[expose] noncomputable def toE3Raw (v : Vec3Z) : E3 :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => (v.1 : ℝ)
    | ⟨1, _⟩ => (v.2.1 : ℝ)
    | ⟨2, _⟩ => (v.2.2 : ℝ))

@[simp] lemma toE3Raw_zero (v : Vec3Z) : toE3Raw v 0 = (v.1 : ℝ) := rfl
@[simp] lemma toE3Raw_one (v : Vec3Z) : toE3Raw v 1 = (v.2.1 : ℝ) := rfl
@[simp] lemma toE3Raw_two (v : Vec3Z) : toE3Raw v 2 = (v.2.2 : ℝ) := rfl

/-- Indexed integer vertex lookup (with default `(0,0,0)`). -/
@[expose] def IntMesh.ptZ (M : IntMesh) (i : ℕ) : Vec3Z :=
  M.verts.getD i (0, 0, 0)

/-- Convert an integer 3D vector to `E3` scaled by `1 / M.scale`. -/
@[expose] noncomputable def IntMesh.toE3 (M : IntMesh) (v : Vec3Z) : E3 :=
  ((M.scale : ℝ)⁻¹) • toE3Raw v

/-- Vertex `i` of `M` in `E3`. -/
@[expose] noncomputable def IntMesh.pt (M : IntMesh) (i : ℕ) : E3 :=
  M.toE3 (M.ptZ i)

/-- The interior witness point `q0 / scale` in `E3`. -/
@[expose] noncomputable def IntMesh.q0E3 (M : IntMesh) : E3 :=
  M.toE3 M.q0

open Classical in
/-- The vertex set of `M` as a `Finset E3`. -/
@[expose] noncomputable def IntMesh.vertSet (M : IntMesh) : Finset E3 :=
  (M.verts.map M.toE3).toFinset

/-- The 3-vertex triangle `Finset E3` corresponding to a face index triple. -/
@[expose] noncomputable def IntMesh.triFinset (M : IntMesh) (t : ℕ × ℕ × ℕ) : Finset E3 :=
  {M.pt t.1, M.pt t.2.1, M.pt t.2.2}

open Classical in
/-- The family of triangular faces of `M` as a `Finset (Finset E3)`. -/
@[expose] noncomputable def IntMesh.faceFinsets (M : IntMesh) : Finset (Finset E3) :=
  (M.tris.map M.triFinset).toFinset

/-- Integer outward normal of a triangle `t` in `M`. -/
@[expose] def IntMesh.faceNormal (M : IntMesh) (t : ℕ × ℕ × ℕ) : Vec3Z :=
  faceNormalZ (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2)

/-! ## 3. Real 3D Cross-Product Algebra -/

/-- Explicit cross product on `E3 = EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def crossR (u v : E3) : E3 :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => u 1 * v 2 - u 2 * v 1
    | ⟨1, _⟩ => u 2 * v 0 - u 0 * v 2
    | ⟨2, _⟩ => u 0 * v 1 - u 1 * v 0)

@[simp] lemma crossR_zero (u v : E3) : crossR u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp] lemma crossR_one (u v : E3) : crossR u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
@[simp] lemma crossR_two (u v : E3) : crossR u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

lemma inner_E3 (u v : E3) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma norm_sq_E3 (u : E3) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_E3]
  ring

lemma E3_ext_iff {u v : E3} :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

lemma toE3Raw_sub (u v : Vec3Z) :
    toE3Raw (subZ u v) = toE3Raw u - toE3Raw v := by
  rw [E3_ext_iff]
  simp [subZ]

lemma toE3Raw_add (u v : Vec3Z) :
    toE3Raw (addZ u v) = toE3Raw u + toE3Raw v := by
  rw [E3_ext_iff]
  simp [addZ]

lemma inner_toE3Raw (u v : Vec3Z) :
    inner ℝ (toE3Raw u) (toE3Raw v) = (dotZ u v : ℝ) := by
  rw [inner_E3]
  simp [dotZ]

lemma crossR_toE3Raw (u v : Vec3Z) :
    crossR (toE3Raw u) (toE3Raw v) = toE3Raw (crossZ u v) := by
  rw [E3_ext_iff]
  simp [crossZ]

lemma norm_sq_toE3Raw (u : Vec3Z) :
    ‖toE3Raw u‖ ^ 2 = (normSqZ u : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_toE3Raw, normSqZ]

lemma toE3Raw_injective : Function.Injective toE3Raw := by
  intro u v h
  rw [E3_ext_iff] at h
  simp only [toE3Raw_zero, toE3Raw_one, toE3Raw_two, Int.cast_inj] at h
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  simp only at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

lemma IntMesh.scale_pos_real (M : IntMesh) : (0 : ℝ) < (M.scale : ℝ) :=
  Nat.cast_pos.mpr M.hscale

lemma IntMesh.toE3_injective (M : IntMesh) : Function.Injective M.toE3 := by
  intro u v h
  have hs : (M.scale : ℝ)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt M.scale_pos_real)
  exact toE3Raw_injective (smul_right_injective E3 hs h)

lemma crossR_self (u : E3) : crossR u u = 0 := by
  rw [E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

lemma crossR_zero_left (v : E3) : crossR 0 v = 0 := by
  rw [E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;> simp

lemma crossR_zero_right (u : E3) : crossR u 0 = 0 := by
  rw [E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;> simp

lemma crossR_anticomm (u v : E3) : crossR u v = -crossR v u := by
  rw [E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

lemma crossR_sub_sub (A B C : E3) :
    crossR (B - A) (C - A) = crossR A B + crossR B C + crossR C A := by
  rw [E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

lemma crossR_smul_left (s : ℝ) (u v : E3) :
    crossR (s • u) v = s • crossR u v := by
  rw [E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

lemma crossR_smul_right (s : ℝ) (u v : E3) :
    crossR u (s • v) = s • crossR u v := by
  rw [E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

lemma inner_crossR_left (u v : E3) : inner ℝ (crossR u v) u = 0 := by
  rw [inner_E3]; simp; ring

lemma inner_crossR_right (u v : E3) : inner ℝ (crossR u v) v = 0 := by
  rw [inner_E3]; simp; ring

/-- Cramer's rule identity in `ℝ³` via cross products. -/
lemma cramer_crossR (n1 n2 n3 d : E3) :
    inner ℝ n1 (crossR n2 n3) • d =
      inner ℝ n1 d • crossR n2 n3 +
      inner ℝ n2 d • crossR n3 n1 +
      inner ℝ n3 d • crossR n1 n2 := by
  rw [E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_E3,
    crossR_zero, crossR_one, crossR_two] <;> ring

/-- Barycentric sum-to-one identity for 3D triangles. -/
lemma crossR_barycentric_sum (A B C y : E3) :
    crossR (B - y) (C - y) + crossR (C - y) (A - y) + crossR (A - y) (B - y) =
      crossR (B - A) (C - A) := by
  rw [E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.sub_apply,
    crossR_zero, crossR_one, crossR_two] <;> ring

/-- Barycentric linear-combination identity in `ℝ³`. -/
lemma crossR_barycentric_comb (A B C y : E3) :
    let n := crossR (B - A) (C - A)
    inner ℝ n (crossR (B - y) (C - y)) • A +
    inner ℝ n (crossR (C - y) (A - y)) • B +
    inner ℝ n (crossR (A - y) (B - y)) • C +
    inner ℝ n (y - A) • n =
      ‖n‖ ^ 2 • y := by
  intro n
  rw [norm_sq_E3, E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [n, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      inner_E3, crossR_zero, crossR_one, crossR_two] <;> ring

/-- Real outward area-weighted normal `(P b - P a) × (P c - P a)` of face `t` of `M`. -/
@[expose] noncomputable def IntMesh.realNormal (M : IntMesh) (t : ℕ × ℕ × ℕ) : E3 :=
  crossR (M.pt t.2.1 - M.pt t.1) (M.pt t.2.2 - M.pt t.1)

/-- Plane offset `⟪n_t, P a⟫` of face `t` of `M`. -/
@[expose] noncomputable def IntMesh.realOffset (M : IntMesh) (t : ℕ × ℕ × ℕ) : ℝ :=
  inner ℝ (M.realNormal t) (M.pt t.1)

lemma IntMesh.realNormal_eq_smul_faceNormal (M : IntMesh) (t : ℕ × ℕ × ℕ) :
    M.realNormal t = ((M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹) • toE3Raw (M.faceNormal t) := by
  unfold IntMesh.realNormal IntMesh.pt IntMesh.toE3 IntMesh.faceNormal faceNormalZ
  rw [← smul_sub, ← smul_sub, crossR_smul_left, crossR_smul_right, smul_smul,
    ← toE3Raw_sub, ← toE3Raw_sub, crossR_toE3Raw]

lemma IntMesh.inner_realNormal_sub (M : IntMesh) (t : ℕ × ℕ × ℕ) (v : Vec3Z) :
    inner ℝ (M.realNormal t) (M.toE3 v - M.pt t.1) =
      ((M.scale : ℝ)⁻¹ ^ 3) * (dotZ (M.faceNormal t) (subZ v (M.ptZ t.1)) : ℝ) := by
  rw [M.realNormal_eq_smul_faceNormal]
  unfold IntMesh.pt IntMesh.toE3
  rw [← smul_sub, ← toE3Raw_sub, real_inner_smul_left, real_inner_smul_right, inner_toE3Raw]
  ring

lemma IntMesh.inner_realNormal_eq_realOffset (M : IntMesh) (t : ℕ × ℕ × ℕ) :
    inner ℝ (M.realNormal t) (M.pt t.1) = M.realOffset t ∧
    inner ℝ (M.realNormal t) (M.pt t.2.1) = M.realOffset t ∧
    inner ℝ (M.realNormal t) (M.pt t.2.2) = M.realOffset t := by
  refine ⟨rfl, ?_, ?_⟩
  · have h : inner ℝ (M.realNormal t) (M.pt t.2.1 - M.pt t.1) = 0 :=
      inner_crossR_left (M.pt t.2.1 - M.pt t.1) (M.pt t.2.2 - M.pt t.1)
    rw [inner_sub_right] at h
    exact sub_eq_zero.mp h
  · have h : inner ℝ (M.realNormal t) (M.pt t.2.2 - M.pt t.1) = 0 :=
      inner_crossR_right (M.pt t.2.1 - M.pt t.1) (M.pt t.2.2 - M.pt t.1)
    rw [inner_sub_right] at h
    exact sub_eq_zero.mp h

lemma IntMesh.inner_realNormal_lt_iff (M : IntMesh) (t : ℕ × ℕ × ℕ) (v : Vec3Z) :
    inner ℝ (M.realNormal t) (M.toE3 v) < M.realOffset t ↔
      dotZ (M.faceNormal t) (subZ v (M.ptZ t.1)) < 0 := by
  have hpos : (0 : ℝ) < (M.scale : ℝ)⁻¹ ^ 3 := pow_pos (inv_pos.mpr M.scale_pos_real) 3
  unfold IntMesh.realOffset
  rw [← sub_lt_zero, ← inner_sub_right, M.inner_realNormal_sub]
  constructor
  · intro h
    have hneg : (dotZ (M.faceNormal t) (subZ v (M.ptZ t.1)) : ℝ) < 0 := by
      by_contra hge
      push Not at hge
      linarith [mul_nonneg (le_of_lt hpos) hge]
    exact_mod_cast hneg
  · intro h
    have hneg : (dotZ (M.faceNormal t) (subZ v (M.ptZ t.1)) : ℝ) < 0 := by exact_mod_cast h
    exact mul_neg_of_pos_of_neg hpos hneg

/-! ## 4. Decidable Kernel Checkers for `IntMesh` -/

/-- Directed forward edges of all triangles in `tris`. -/
@[expose] def fwdEdges (tris : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  tris.flatMap fun (a, b, c) => [(a, b), (b, c), (c, a)]

/-- Directed reverse edges of all triangles in `tris`. -/
@[expose] def revEdges (tris : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  tris.flatMap fun (a, b, c) => [(b, a), (c, b), (a, c)]

/-- All vertex incidences across all triangles in `tris`. -/
@[expose] def vertIncidences (tris : List (ℕ × ℕ × ℕ)) : List ℕ :=
  tris.flatMap fun (a, b, c) => [a, b, c]

/-- `O(n log n)` check that `M.verts` has pairwise distinct integer coordinates. -/
@[expose] def IntMesh.checkVertsDistinct (M : IntMesh) : Bool :=
  isStrictlySorted ltVec3Z (msort leVec3Z M.verts)

/-- Check that all triangle indices are in bounds and pairwise distinct per triangle. -/
@[expose] def IntMesh.checkTrisValid (M : IntMesh) : Bool :=
  let n := M.verts.length
  M.tris.all fun (a, b, c) =>
    decide (a < n) && decide (b < n) && decide (c < n) &&
    decide (a ≠ b) && decide (b ≠ c) && decide (c ≠ a)

/-- `O(m log n)` check that `M.q0` is strictly on the negative side of every face plane. -/
@[expose] def IntMesh.checkQ0Inside (M : IntMesh) : Bool :=
  let tree := BitTree.ofList M.verts
  M.tris.all fun (a, b, c) =>
    let pa := tree.getD a (0, 0, 0)
    let pb := tree.getD b (0, 0, 0)
    let pc := tree.getD c (0, 0, 0)
    decide (dotZ (faceNormalZ pa pb pc) (subZ M.q0 pa) < 0)

/-- `O(m log m)` check that `M.tris` forms a closed oriented 2-manifold (every directed edge
appears at most once, and has a matching opposite directed edge). -/
@[expose] def IntMesh.checkClosedManifold (M : IntMesh) : Bool :=
  let sf := msort lePairNat (fwdEdges M.tris)
  let sr := msort lePairNat (revEdges M.tris)
  isStrictlySorted ltPairNat sf && (sf == sr)

/-- `O(m log m)` check that every vertex `0..n-1` appears in at least `d` triangles. -/
@[expose] def checkMinDegree (n : ℕ) (tris : List (ℕ × ℕ × ℕ)) (d : ℕ) : Bool :=
  let s := msort (fun a b => decide (a ≤ b)) (vertIncidences tris)
  checkSortedRunsGE d 0 n s

/-- `O(m log n)` check that `M.tris` contains 3 faces with linearly independent normals. -/
@[expose] def IntMesh.checkNormalsSpan3 (M : IntMesh) : Bool :=
  let tree := BitTree.ofList M.verts
  let normOf := fun (a, b, c) =>
    faceNormalZ (tree.getD a (0, 0, 0)) (tree.getD b (0, 0, 0)) (tree.getD c (0, 0, 0))
  match M.tris with
  | [] => false
  | f0 :: rest =>
    let n0 := normOf f0
    match rest.find? (fun f1 => crossZ n0 (normOf f1) != (0, 0, 0)) with
    | none => false
    | some f1 =>
      let c01 := crossZ n0 (normOf f1)
      rest.any (fun f2 => dotZ c01 (normOf f2) != 0)

/-- All fast `O(m log m)` structural checks combined (everything except the `O(m · n)` face
convexity check, which can be checked either in one shot or in chunks). -/
@[expose] def IntMesh.checkStructure (M : IntMesh) : Bool :=
  decide (0 < M.verts.length) &&
  M.checkVertsDistinct &&
  M.checkTrisValid &&
  M.checkQ0Inside &&
  M.checkClosedManifold &&
  checkMinDegree M.verts.length M.tris 3 &&
  M.checkNormalsSpan3

/-- Check strict convexity of a single triangle `(pa, pb, pc)` against all vertices in `verts`. -/
@[expose] def checkFaceConvexAt (verts : List Vec3Z) (pa pb pc : Vec3Z) : Bool :=
  let nf := faceNormalZ pa pb pc
  verts.all fun p =>
    (p == pa) || (p == pb) || (p == pc) || decide (dotZ nf (subZ p pa) < 0)

/-- Check strict convexity on a slice `ts` of triangles using `BitTree` vertex lookup. -/
@[expose] def checkFacesConvexSlice (verts : List Vec3Z) (ts : List (ℕ × ℕ × ℕ)) : Bool :=
  let tree := BitTree.ofList verts
  ts.all fun (a, b, c) =>
    checkFaceConvexAt verts (tree.getD a (0, 0, 0)) (tree.getD b (0, 0, 0)) (tree.getD c (0, 0, 0))

/-- Full single-shot check of face convexity across all triangles of `M`. -/
@[expose] def IntMesh.checkFacesConvex (M : IntMesh) : Bool :=
  checkFacesConvexSlice M.verts M.tris

/-- One-shot full polytope check (ideal for small/medium meshes up to ~500 faces). -/
@[expose] def IntMesh.checkAll (M : IntMesh) : Bool :=
  M.checkStructure && M.checkFacesConvex

/-! ### Chunk-stitching helpers for huge meshes -/

/-- Helper for `checkRangesCover` (exposed for cross-module `decide +kernel`). -/
@[expose] def checkRangesCoverGo (total : ℕ) (pos : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (total ≤ pos)
  | (lo, len) :: rest => decide (lo ≤ pos) && checkRangesCoverGo total (max pos (lo + len)) rest

/-- Check that a list of `(start, len)` ranges covers `[0, total)`. -/
@[expose] def checkRangesCover (total : ℕ) (ranges : List (ℕ × ℕ)) : Bool :=
  checkRangesCoverGo total 0 ranges

lemma checkRangesCoverGo_spec (total : ℕ) :
    ∀ (ranges : List (ℕ × ℕ)) (pos : ℕ),
      checkRangesCoverGo total pos ranges = true →
      ∀ i, pos ≤ i → i < total →
        ∃ r ∈ ranges, r.1 ≤ i ∧ i < r.1 + r.2
  | [], pos, h, i, h1, h2 => by
    simp only [checkRangesCoverGo, decide_eq_true_eq] at h
    omega
  | (lo, len) :: rest, pos, h, i, h1, h2 => by
    simp only [checkRangesCoverGo, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hi : i < lo + len
    · exact ⟨(lo, len), List.mem_cons_self .., by omega, hi⟩
    · obtain ⟨r, hr, hlo, hhi⟩ := checkRangesCoverGo_spec total rest (max pos (lo + len)) h.2 i
        (by omega) h2
      exact ⟨r, List.mem_cons_of_mem _ hr, hlo, hhi⟩

/-- Combine chunked slice proofs over `(l.drop lo).take len` into `∀ x ∈ l, P x`. -/
theorem forall_mem_of_chunks {α : Type*} {P : α → Prop} (l : List α)
    (chunks : List (ℕ × ℕ))
    (hcover : checkRangesCover l.length chunks = true)
    (hchunks : ∀ c ∈ chunks, ∀ x ∈ (l.drop c.1).take c.2, P x) :
    ∀ x ∈ l, P x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨⟨lo, len⟩, hmem, hlo, hhi⟩ :=
    checkRangesCoverGo_spec l.length chunks 0 hcover i (Nat.zero_le _) hi
  apply hchunks (lo, len) hmem
  have hj : i - lo < ((l.drop lo).take len).length := by
    simp only [List.length_take, List.length_drop]
    omega
  have heq : ((l.drop lo).take len)[i - lo]'hj = l[i]'hi := by
    simp only [List.getElem_take, List.getElem_drop]
    congr 1
    omega
  rw [← heq]
  exact List.getElem_mem hj

theorem checkFacesConvexSlice_spec (M : IntMesh) (ts : List (ℕ × ℕ × ℕ))
    (h : checkFacesConvexSlice M.verts ts = true) :
    ∀ t ∈ ts, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true := by
  intro ⟨a, b, c⟩ ht
  simp only [checkFacesConvexSlice, List.all_eq_true] at h
  have h1 := h (a, b, c) ht
  simpa only [BitTree.getD_ofList, IntMesh.ptZ] using h1

/-! ## 5. Core Generic Polytope Theorems -/

lemma IntMesh.verts_nodup_of_check (M : IntMesh) (h : M.checkVertsDistinct = true) :
    M.verts.Nodup := by
  have hnd : (msort leVec3Z M.verts).Nodup :=
    nodup_of_isStrictlySorted ltVec3Z ltVec3Z_irrefl ltVec3Z_trans _ h
  exact (msort_perm leVec3Z M.verts).nodup_iff.mp hnd

lemma IntMesh.ptZ_mem_verts (M : IntMesh) {i : ℕ} (hi : i < M.verts.length) :
    M.ptZ i ∈ M.verts := by
  unfold IntMesh.ptZ
  rw [list_getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

lemma IntMesh.pt_mem_vertSet (M : IntMesh) {i : ℕ} (hi : i < M.verts.length) :
    M.pt i ∈ M.vertSet := by
  unfold IntMesh.vertSet IntMesh.pt
  rw [List.mem_toFinset]
  exact List.mem_map_of_mem (M.ptZ_mem_verts hi)

lemma IntMesh.ptZ_inj_of_nodup (M : IntMesh) (hnd : M.verts.Nodup)
    {i j : ℕ} (hi : i < M.verts.length) (hj : j < M.verts.length)
    (heq : M.ptZ i = M.ptZ j) : i = j := by
  unfold IntMesh.ptZ at heq
  rw [list_getD_eq_getElem _ _ hi, list_getD_eq_getElem _ _ hj] at heq
  exact (List.Nodup.getElem_inj_iff hnd).mp heq

lemma IntMesh.pt_inj_of_nodup (M : IntMesh) (hnd : M.verts.Nodup)
    {i j : ℕ} (hi : i < M.verts.length) (hj : j < M.verts.length)
    (heq : M.pt i = M.pt j) : i = j :=
  M.ptZ_inj_of_nodup hnd hi hj (M.toE3_injective heq)

/-- Exact vertex count when `checkVertsDistinct` holds. -/
theorem IntMesh.vertSet_card_of_distinct (M : IntMesh) (h : M.checkVertsDistinct = true) :
    M.vertSet.card = M.verts.length := by
  have hnd : (M.verts.map M.toE3).Nodup :=
    (M.verts_nodup_of_check h).map M.toE3_injective
  unfold IntMesh.vertSet
  rw [List.toFinset_card_of_nodup hnd, List.length_map]

/-- Every `IntMesh` has rational vertex coordinates. -/
theorem IntMesh.isRationalPolytope_vertSet (M : IntMesh) :
    IsRationalPolytope M.vertSet := by
  intro p hp i
  unfold IntMesh.vertSet at hp
  rw [List.mem_toFinset, List.mem_map] at hp
  obtain ⟨v, _, rfl⟩ := hp
  fin_cases i
  · refine ⟨(v.1 : ℚ) / (M.scale : ℚ), ?_⟩
    simp [IntMesh.toE3, div_eq_inv_mul]
  · refine ⟨(v.2.1 : ℚ) / (M.scale : ℚ), ?_⟩
    simp [IntMesh.toE3, div_eq_inv_mul]
  · refine ⟨(v.2.2 : ℚ) / (M.scale : ℚ), ?_⟩
    simp [IntMesh.toE3, div_eq_inv_mul]

lemma IntMesh.trisValid_spec (M : IntMesh) (h : M.checkTrisValid = true)
    {a b c : ℕ} (ht : (a, b, c) ∈ M.tris) :
    a < M.verts.length ∧ b < M.verts.length ∧ c < M.verts.length ∧
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  simp only [IntMesh.checkTrisValid, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := h (a, b, c) ht
  tauto

lemma IntMesh.q0Inside_spec (M : IntMesh) (h : M.checkQ0Inside = true)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ M.tris) :
    inner ℝ (M.realNormal t) M.q0E3 < M.realOffset t := by
  rcases t with ⟨a, b, c⟩
  simp only [IntMesh.checkQ0Inside, List.all_eq_true, decide_eq_true_eq] at h
  have h1 := h (a, b, c) ht
  simp only [BitTree.getD_ofList] at h1
  exact (M.inner_realNormal_lt_iff (a, b, c) M.q0).mpr h1

lemma IntMesh.realNormal_ne_zero_of_q0 (M : IntMesh) (hq0 : M.checkQ0Inside = true)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ M.tris) : M.realNormal t ≠ 0 := by
  intro h0
  have hlt := M.q0Inside_spec hq0 ht
  unfold IntMesh.realOffset at hlt
  rw [h0, inner_zero_left, inner_zero_left] at hlt
  exact lt_irrefl 0 hlt

lemma IntMesh.closedManifold_spec (M : IntMesh) (h : M.checkClosedManifold = true) :
    (fwdEdges M.tris).Nodup ∧ (fwdEdges M.tris).Perm (revEdges M.tris) := by
  simp only [IntMesh.checkClosedManifold, Bool.and_eq_true, beq_iff_eq] at h
  have hnd_sf : (msort lePairNat (fwdEdges M.tris)).Nodup :=
    nodup_of_isStrictlySorted ltPairNat ltPairNat_irrefl ltPairNat_trans _ h.1
  have hpf := msort_perm lePairNat (fwdEdges M.tris)
  have hpr := msort_perm lePairNat (revEdges M.tris)
  refine ⟨hpf.nodup_iff.mp hnd_sf, ?_⟩
  exact hpf.symm.trans (h.2 ▸ hpr)

/-- Reusable helper: if `p ∈ M.vertSet` and `p ∉ M.triFinset t`, then `checkFaceConvexAt` gives
`inner ℝ (M.realNormal t) p < M.realOffset t`. -/
lemma IntMesh.inner_realNormal_lt_of_not_mem_tri (M : IntMesh)
    {t : ℕ × ℕ × ℕ}
    (hconv : checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    {p : E3} (hp : p ∈ M.vertSet) (hpnot : p ∉ M.triFinset t) :
    inner ℝ (M.realNormal t) p < M.realOffset t := by
  unfold IntMesh.vertSet at hp
  rw [List.mem_toFinset, List.mem_map] at hp
  obtain ⟨v, hv, rfl⟩ := hp
  simp only [checkFaceConvexAt, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hconv
  have h1 := hconv v hv
  simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hpnot
  rcases h1 with ((h | h) | h) | h
  · exact absurd (by unfold IntMesh.pt; rw [h]) hpnot.1
  · exact absurd (by unfold IntMesh.pt; rw [h]) hpnot.2.1
  · exact absurd (by unfold IntMesh.pt; rw [h]) hpnot.2.2
  · exact (M.inner_realNormal_lt_iff t v).mpr h

lemma IntMesh.isFace_of_check (M : IntMesh)
    (hnd : M.verts.Nodup)
    (hval : M.checkTrisValid = true)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ M.tris)
    (hconv : checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true) :
    IsFace M.vertSet (M.triFinset t) := by
  rcases t with ⟨a, b, c⟩
  obtain ⟨ha, hb, hc, hab, hbc, hca⟩ := M.trisValid_spec hval ht
  have hab' : M.pt a ≠ M.pt b := fun heq => hab (M.pt_inj_of_nodup hnd ha hb heq)
  have hbc' : M.pt b ≠ M.pt c := fun heq => hbc (M.pt_inj_of_nodup hnd hb hc heq)
  have hca' : M.pt c ≠ M.pt a := fun heq => hca (M.pt_inj_of_nodup hnd hc ha heq)
  refine ⟨?_, ?_, M.realNormal (a, b, c), M.realOffset (a, b, c), ?_, ?_⟩
  · intro p hp
    simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact M.pt_mem_vertSet ha
    · exact M.pt_mem_vertSet hb
    · exact M.pt_mem_vertSet hc
  · unfold IntMesh.triFinset
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc']
    · simp [hab', hca'.symm]
  · intro p hp
    have heq := M.inner_realNormal_eq_realOffset (a, b, c)
    simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact heq.1
    · exact heq.2.1
    · exact heq.2.2
  · intro p hp hpnot
    exact M.inner_realNormal_lt_of_not_mem_tri hconv hp hpnot

lemma IntMesh.inner_realNormal_le_of_check (M : IntMesh)
    {t : ℕ × ℕ × ℕ}
    (hconv : checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    {p : E3} (hp : p ∈ M.vertSet) :
    inner ℝ (M.realNormal t) p ≤ M.realOffset t := by
  by_cases hmem : p ∈ M.triFinset t
  · have heq := M.inner_realNormal_eq_realOffset t
    simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact le_of_eq heq.1
    · exact le_of_eq heq.2.1
    · exact le_of_eq heq.2.2
  · exact le_of_lt (M.inner_realNormal_lt_of_not_mem_tri hconv hp hmem)

lemma count_vertIncidences_eq_length_filter (tris : List (ℕ × ℕ × ℕ))
    (hdistinct : ∀ t ∈ tris, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) (v : ℕ) :
    (vertIncidences tris).count v =
      (tris.filter fun t => (v == t.1) || (v == t.2.1) || (v == t.2.2)).length := by
  induction tris with
  | nil => simp [vertIncidences]
  | cons t ts ih =>
    rcases t with ⟨a, b, c⟩
    obtain ⟨hab, hbc, hca⟩ := hdistinct (a, b, c) (List.mem_cons_self ..)
    have hts : ∀ x ∈ ts, x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.2.2 ≠ x.1 :=
      fun x hx => hdistinct x (List.mem_cons_of_mem _ hx)
    have hcons : vertIncidences ((a, b, c) :: ts) = [a, b, c] ++ vertIncidences ts := rfl
    rw [hcons, List.count_append, ih hts, List.filter_cons]
    by_cases h1 : v = a
    · subst h1
      have hne2 : (v == b) = false := beq_false_of_ne hab
      have hne3 : (v == c) = false := beq_false_of_ne hca.symm
      simp [hab.symm, hca, hne2, hne3]
      omega
    · by_cases h2 : v = b
      · subst h2
        have hne1 : (v == a) = false := beq_false_of_ne h1
        have hne3 : (v == c) = false := beq_false_of_ne hbc
        simp [Ne.symm h1, hbc.symm, hne1, hne3]
        omega
      · by_cases h3 : v = c
        · subst h3
          have hne1 : (v == a) = false := beq_false_of_ne h1
          have hne2 : (v == b) = false := beq_false_of_ne h2
          simp [Ne.symm h1, Ne.symm h2, hne1, hne2]
          omega
        · have hne1 : (v == a) = false := beq_false_of_ne h1
          have hne2 : (v == b) = false := beq_false_of_ne h2
          have hne3 : (v == c) = false := beq_false_of_ne h3
          simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, hne1, hne2, hne3]

lemma checkMinDegree_spec (n : ℕ) (tris : List (ℕ × ℕ × ℕ)) (d : ℕ)
    (hdistinct : ∀ t ∈ tris, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1)
    (hdeg : checkMinDegree n tris d = true) :
    ∀ v < n, d ≤ (tris.filter fun t => (v == t.1) || (v == t.2.1) || (v == t.2.2)).length := by
  intro v hv
  have h1 := checkSortedRunsGE_spec d n 0 _ hdeg v (Nat.zero_le _) (by omega)
  have hperm := msort_perm (fun a b => decide (a ≤ b)) (vertIncidences tris)
  rw [hperm.count_eq, count_vertIncidences_eq_length_filter tris hdistinct] at h1
  exact h1

/-- If `fwdEdges tris` has `Nodup`, at most 2 triangles in `tris` can contain both `u` and `v`. -/
lemma length_filter_both_le_two (tris : List (ℕ × ℕ × ℕ))
    (hnd : (fwdEdges tris).Nodup)
    (u v : ℕ) (huv : u ≠ v) :
    (tris.filter fun t =>
      ((u == t.1) || (u == t.2.1) || (u == t.2.2)) &&
      ((v == t.1) || (v == t.2.1) || (v == t.2.2))).length ≤ 2 := by
  have hcount : ∀ l : List (ℕ × ℕ × ℕ),
      (l.filter fun t =>
        ((u == t.1) || (u == t.2.1) || (u == t.2.2)) &&
        ((v == t.1) || (v == t.2.1) || (v == t.2.2))).length ≤
      (fwdEdges l).count (v, u) + (fwdEdges l).count (u, v) := by
    intro l
    induction l with
    | nil => simp [fwdEdges]
    | cons t ts ih =>
      rcases t with ⟨a, b, c⟩
      have hcons : fwdEdges ((a, b, c) :: ts) = [(a, b), (b, c), (c, a)] ++ fwdEdges ts := rfl
      rw [hcons, List.count_append, List.count_append, List.filter_cons]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
        have hmem : (v, u) ∈ [(a, b), (b, c), (c, a)] ∨ (u, v) ∈ [(a, b), (b, c), (c, a)] := by
          rcases hcond.1 with (rfl | rfl) | rfl <;> rcases hcond.2 with (rfl | rfl) | rfl
          · exact absurd rfl huv
          · right; simp
          · left; simp
          · left; simp
          · exact absurd rfl huv
          · right; simp
          · right; simp
          · left; simp
          · exact absurd rfl huv
        have hpos : 1 ≤ ([(a, b), (b, c), (c, a)] : List (ℕ × ℕ)).count (v, u) +
            ([(a, b), (b, c), (c, a)] : List (ℕ × ℕ)).count (u, v) := by
          rcases hmem with hm | hm
          · have := List.count_pos_iff.mpr hm; omega
          · have := List.count_pos_iff.mpr hm; omega
        simp only [List.length_cons]
        omega
      · omega
  have h1 := hcount tris
  have hle1 : (fwdEdges tris).count (v, u) ≤ 1 := List.nodup_iff_count_le_one.mp hnd (v, u)
  have hle2 : (fwdEdges tris).count (u, v) ≤ 1 := List.nodup_iff_count_le_one.mp hnd (u, v)
  omega

/-- Every vertex of a valid closed manifold mesh with degree ≥ 3 is an extreme point of `conv(S)`. -/
lemma IntMesh.mem_extremePoints_of_checks (M : IntMesh)
    (hnd : M.verts.Nodup)
    (hval : M.checkTrisValid = true)
    (hmani : M.checkClosedManifold = true)
    (hdeg : checkMinDegree M.verts.length M.tris 3 = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true) :
    ∀ p ∈ M.vertSet, p ∈ (convexHull ℝ (M.vertSet : Set E3)).extremePoints ℝ := by
  intro p hp
  have hp_mem : p ∈ M.verts.map M.toE3 := List.mem_toFinset.mp hp
  obtain ⟨pv, hpv_mem, rfl⟩ := List.mem_map.mp hp_mem
  obtain ⟨v, hv_lt, hv_eq⟩ := List.mem_iff_getElem.mp hpv_mem
  have hpv_eq : M.pt v = M.toE3 pv := by
    unfold IntMesh.pt IntMesh.ptZ
    rw [list_getD_eq_getElem _ _ hv_lt, hv_eq]
  rw [← hpv_eq]
  let Fv := M.tris.filter fun t => (v == t.1) || (v == t.2.1) || (v == t.2.2)
  let Nv : E3 := (Fv.map M.realNormal).sum
  let Cv : ℝ := inner ℝ Nv (M.pt v)
  have hdistinct : ∀ t ∈ M.tris, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 :=
    fun t ht => by
      have := M.trisValid_spec hval ht
      exact ⟨this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2⟩
  have hFv_ge3 : 3 ≤ Fv.length :=
    checkMinDegree_spec M.verts.length M.tris 3 hdistinct hdeg v hv_lt
  have hfwd_nd : (fwdEdges M.tris).Nodup := (M.closedManifold_spec hmani).1
  have hinner_sum : ∀ (l : List (ℕ × ℕ × ℕ)) (x : E3),
      inner ℝ (l.map M.realNormal).sum x = (l.map fun t => inner ℝ (M.realNormal t) x).sum := by
    intro l x
    induction l with
    | nil => simp
    | cons t ts ih => simp [inner_add_left, ih]
  have hNv_le : ∀ q ∈ M.vertSet, inner ℝ Nv q ≤ Cv := by
    intro q hq
    rw [show Cv = inner ℝ Nv (M.pt v) from rfl, hinner_sum, hinner_sum]
    apply list_sum_map_le
    intro t ht
    have ht_mem : t ∈ M.tris := (List.mem_filter.mp ht).1
    have hv_in : v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
      have hcond := (List.mem_filter.mp ht).2
      simp only [Bool.or_eq_true, beq_iff_eq] at hcond
      tauto
    have heq := M.inner_realNormal_eq_realOffset t
    have hvt : inner ℝ (M.realNormal t) (M.pt v) = M.realOffset t := by
      rcases hv_in with rfl | rfl | rfl <;> [exact heq.1; exact heq.2.1; exact heq.2.2]
    rw [hvt]
    exact M.inner_realNormal_le_of_check (hconv t ht_mem) hq
  have hNv_lt : ∀ q ∈ M.vertSet, q ≠ M.pt v → inner ℝ Nv q < Cv := by
    intro q hq hqne
    have hq_map : q ∈ M.verts.map M.toE3 := List.mem_toFinset.mp hq
    obtain ⟨qv, hqv_mem, rfl⟩ := List.mem_map.mp hq_map
    obtain ⟨u, hu_lt, hu_eq⟩ := List.mem_iff_getElem.mp hqv_mem
    have hqv_eq : M.pt u = M.toE3 qv := by
      unfold IntMesh.pt IntMesh.ptZ
      rw [list_getD_eq_getElem _ _ hu_lt, hu_eq]
    rw [← hqv_eq] at hqne ⊢
    have huv : u ≠ v := fun h => hqne (by rw [h])
    have hex : ∃ t ∈ Fv, ¬ (u = t.1 ∨ u = t.2.1 ∨ u = t.2.2) := by
      by_contra hall
      push Not at hall
      have heq_filt : (M.tris.filter fun t =>
          ((u == t.1) || (u == t.2.1) || (u == t.2.2)) &&
          ((v == t.1) || (v == t.2.1) || (v == t.2.2))) = Fv := by
        rw [← List.filter_filter]
        apply List.filter_eq_self.mpr
        intro t ht
        have hu_in := hall t ht
        simp only [Bool.or_eq_true, beq_iff_eq]
        tauto
      have hle2 := length_filter_both_le_two M.tris hfwd_nd u v huv
      rw [heq_filt] at hle2
      omega
    obtain ⟨t0, ht0_mem, ht0_notu⟩ := hex
    have hterm_le : ∀ t ∈ Fv, inner ℝ (M.realNormal t) (M.pt u) ≤ inner ℝ (M.realNormal t) (M.pt v) := by
      intro t ht
      have ht_mem : t ∈ M.tris := (List.mem_filter.mp ht).1
      have hv_in : v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
        have hcond := (List.mem_filter.mp ht).2
        simp only [Bool.or_eq_true, beq_iff_eq] at hcond
        tauto
      have heq := M.inner_realNormal_eq_realOffset t
      have hvt : inner ℝ (M.realNormal t) (M.pt v) = M.realOffset t := by
        rcases hv_in with rfl | rfl | rfl <;> [exact heq.1; exact heq.2.1; exact heq.2.2]
      rw [hvt]
      exact M.inner_realNormal_le_of_check (hconv t ht_mem) (M.pt_mem_vertSet hu_lt)
    have hterm_lt : inner ℝ (M.realNormal t0) (M.pt u) < inner ℝ (M.realNormal t0) (M.pt v) := by
      have ht0_tris : t0 ∈ M.tris := (List.mem_filter.mp ht0_mem).1
      have hv_in : v = t0.1 ∨ v = t0.2.1 ∨ v = t0.2.2 := by
        have hcond := (List.mem_filter.mp ht0_mem).2
        simp only [Bool.or_eq_true, beq_iff_eq] at hcond
        tauto
      have heq := M.inner_realNormal_eq_realOffset t0
      have hvt : inner ℝ (M.realNormal t0) (M.pt v) = M.realOffset t0 := by
        rcases hv_in with rfl | rfl | rfl <;> [exact heq.1; exact heq.2.1; exact heq.2.2]
      rw [hvt]
      have hnot_tri : M.pt u ∉ M.triFinset t0 := by
        have hval0 := M.trisValid_spec hval ht0_tris
        simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => ht0_notu (Or.inl (M.pt_inj_of_nodup hnd hu_lt hval0.1 h)),
                fun h => ht0_notu (Or.inr (Or.inl (M.pt_inj_of_nodup hnd hu_lt hval0.2.1 h))),
                fun h => ht0_notu (Or.inr (Or.inr (M.pt_inj_of_nodup hnd hu_lt hval0.2.2.1 h)))⟩
      exact M.inner_realNormal_lt_of_not_mem_tri (hconv t0 ht0_tris)
        (M.pt_mem_vertSet hu_lt) hnot_tri
    rw [show Cv = inner ℝ Nv (M.pt v) from rfl, hinner_sum, hinner_sum]
    exact list_sum_map_lt _ _ Fv hterm_le ⟨t0, ht0_mem, hterm_lt⟩
  have huniq : ∀ x ∈ convexHull ℝ (M.vertSet : Set E3), inner ℝ Nv x = Cv → x = M.pt v := by
    intro x hx hxe
    rw [Finset.convexHull_eq] at hx
    obtain ⟨w, hw0, hw1, rfl⟩ := hx
    rw [Finset.centerMass_eq_of_sum_1 _ id hw1] at hxe ⊢
    simp only [id_eq] at hxe ⊢
    have hdiff_sum : ∑ q ∈ M.vertSet, w q * (Cv - inner ℝ Nv q) = 0 := by
      have h1 : ∑ q ∈ M.vertSet, w q * Cv = Cv := by
        rw [← Finset.sum_mul, hw1, one_mul]
      have h2 : ∑ q ∈ M.vertSet, w q * inner ℝ Nv q = Cv := by
        rw [← hxe, inner_sum]
        congr 1; ext q; rw [real_inner_smul_right]
      calc ∑ q ∈ M.vertSet, w q * (Cv - inner ℝ Nv q)
          = ∑ q ∈ M.vertSet, (w q * Cv - w q * inner ℝ Nv q) := by
              congr 1; ext q; ring
        _ = (∑ q ∈ M.vertSet, w q * Cv) - (∑ q ∈ M.vertSet, w q * inner ℝ Nv q) :=
              Finset.sum_sub_distrib _ _
        _ = 0 := by rw [h1, h2, sub_self]
    have hzero : ∀ q ∈ M.vertSet, q ≠ M.pt v → w q = 0 := by
      intro q hq hqne
      have hterm0 : w q * (Cv - inner ℝ Nv q) = 0 := by
        have hall_nonneg : ∀ r ∈ M.vertSet, 0 ≤ w r * (Cv - inner ℝ Nv r) :=
          fun r hr => mul_nonneg (hw0 r hr) (sub_nonneg.mpr (hNv_le r hr))
        exact (Finset.sum_eq_zero_iff_of_nonneg hall_nonneg).mp hdiff_sum q hq
      have hpos : 0 < Cv - inner ℝ Nv q := sub_pos.mpr (hNv_lt q hq hqne)
      rcases mul_eq_zero.mp hterm0 with h | h
      · exact h
      · linarith
    have hwv : w (M.pt v) = 1 := by
      rw [← hw1, Finset.sum_eq_single (M.pt v)]
      · intro q hq hqne; exact hzero q hq hqne
      · intro hnot; exact absurd (M.pt_mem_vertSet hv_lt) hnot
    rw [Finset.sum_eq_single (M.pt v)]
    · rw [hwv, one_smul]
    · intro q hq hqne; rw [hzero q hq hqne, zero_smul]
    · intro hnot; exact absurd (M.pt_mem_vertSet hv_lt) hnot
  have hconv_le : ∀ x ∈ convexHull ℝ (M.vertSet : Set E3), inner ℝ Nv x ≤ Cv := by
    have hsub : convexHull ℝ (M.vertSet : Set E3) ⊆ {x : E3 | inner ℝ Nv x ≤ Cv} := by
      apply convexHull_min
      · intro q hq; exact hNv_le q hq
      · intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        exact convex_comb_le ha hb hab hx hy
    exact fun x hx => hsub hx
  refine ⟨subset_convexHull ℝ (M.vertSet : Set E3) (M.pt_mem_vertSet hv_lt), ?_⟩
  intro x₁ hx₁ x₂ hx₂ hseg
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have h1 := hconv_le x₁ hx₁
  have h2 := hconv_le x₂ hx₂
  have hEq : a * inner ℝ Nv x₁ + b * inner ℝ Nv x₂ = Cv := by
    calc a * inner ℝ Nv x₁ + b * inner ℝ Nv x₂
        = inner ℝ Nv (a • x₁ + b • x₂) := by
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = Cv := by rw [hcomb]
  have hx1_eq : inner ℝ Nv x₁ = Cv := convex_comb_eq_left ha hb hab h1 h2 hEq
  exact huniq x₁ hx₁ hx1_eq

lemma IntMesh.sum_realNormal_eq_sum_fwd (M : IntMesh) :
    ∀ l : List (ℕ × ℕ × ℕ),
      (l.map M.realNormal).sum =
        ((fwdEdges l).map fun e => crossR (M.pt e.1) (M.pt e.2)).sum
  | [] => by simp [fwdEdges]
  | (a, b, c) :: ts => by
    have hcons : fwdEdges ((a, b, c) :: ts) = [(a, b), (b, c), (c, a)] ++ fwdEdges ts := rfl
    rw [List.map_cons, List.sum_cons, hcons, List.map_append, List.sum_append,
      M.sum_realNormal_eq_sum_fwd ts]
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
    unfold IntMesh.realNormal
    rw [crossR_sub_sub]
    abel

lemma IntMesh.sum_rev_eq_neg_sum_fwd (M : IntMesh) :
    ∀ l : List (ℕ × ℕ × ℕ),
      ((revEdges l).map fun e => crossR (M.pt e.1) (M.pt e.2)).sum =
        -((fwdEdges l).map fun e => crossR (M.pt e.1) (M.pt e.2)).sum
  | [] => by simp [fwdEdges, revEdges]
  | (a, b, c) :: ts => by
    have hf : fwdEdges ((a, b, c) :: ts) = [(a, b), (b, c), (c, a)] ++ fwdEdges ts := rfl
    have hr : revEdges ((a, b, c) :: ts) = [(b, a), (c, b), (a, c)] ++ revEdges ts := rfl
    rw [hf, hr, List.map_append, List.sum_append, List.map_append, List.sum_append,
      M.sum_rev_eq_neg_sum_fwd ts]
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
    rw [crossR_anticomm (M.pt b) (M.pt a), crossR_anticomm (M.pt c) (M.pt b),
      crossR_anticomm (M.pt a) (M.pt c)]
    abel

/-- Minkowski's algebraic identity: on a closed oriented 2-manifold, the sum of area-weighted
outward face normals is zero. -/
lemma IntMesh.sum_realNormal_eq_zero (M : IntMesh) (hmani : M.checkClosedManifold = true) :
    (M.tris.map M.realNormal).sum = 0 := by
  have hperm := (M.closedManifold_spec hmani).2
  have hpeq : ((fwdEdges M.tris).map fun e => crossR (M.pt e.1) (M.pt e.2)).sum =
      ((revEdges M.tris).map fun e => crossR (M.pt e.1) (M.pt e.2)).sum :=
    (hperm.map _).sum_eq
  rw [M.sum_realNormal_eq_sum_fwd]
  set X := ((fwdEdges M.tris).map fun e => crossR (M.pt e.1) (M.pt e.2)).sum
  have hneg : X = -X := hpeq.trans (M.sum_rev_eq_neg_sum_fwd M.tris)
  have hadd : X + X = 0 := by
    conv_lhs => rhs; rw [hneg]
    exact add_neg_cancel X
  rw [← two_smul ℝ] at hadd
  exact (smul_eq_zero.mp hadd).resolve_left two_ne_zero

/-- If `checkNormalsSpan3` holds, no nonzero vector is orthogonal to all face normals. -/
lemma IntMesh.exists_inner_ne_zero_of_span3 (M : IntMesh) (hspan : M.checkNormalsSpan3 = true)
    {d : E3} (hd : d ≠ 0) :
    ∃ t ∈ M.tris, inner ℝ (M.realNormal t) d ≠ 0 := by
  unfold IntMesh.checkNormalsSpan3 at hspan
  cases htris : M.tris with
  | nil => simp [htris] at hspan
  | cons f0 rest =>
    rw [htris] at hspan
    dsimp only at hspan
    cases hfind : rest.find? (fun f1 =>
        crossZ (faceNormalZ ((BitTree.ofList M.verts).getD f0.1 (0, 0, 0))
            ((BitTree.ofList M.verts).getD f0.2.1 (0, 0, 0))
            ((BitTree.ofList M.verts).getD f0.2.2 (0, 0, 0)))
          (faceNormalZ ((BitTree.ofList M.verts).getD f1.1 (0, 0, 0))
            ((BitTree.ofList M.verts).getD f1.2.1 (0, 0, 0))
            ((BitTree.ofList M.verts).getD f1.2.2 (0, 0, 0))) != (0, 0, 0)) with
    | none => simp [hfind] at hspan
    | some f1 =>
      rw [hfind] at hspan
      dsimp only at hspan
      rw [List.any_eq_true] at hspan
      obtain ⟨f2, hf2_rest, hf2_nz⟩ := hspan
      have hf1_rest : f1 ∈ rest := List.mem_of_find?_eq_some hfind
      have hf0_mem : f0 ∈ f0 :: rest := List.mem_cons_self ..
      have hf1_mem : f1 ∈ f0 :: rest := List.mem_cons_of_mem _ hf1_rest
      have hf2_mem : f2 ∈ f0 :: rest := List.mem_cons_of_mem _ hf2_rest
      simp only [BitTree.getD_ofList, bne_iff_ne, ne_eq] at hf2_nz
      have hdet_int : dotZ (crossZ (M.faceNormal f0) (M.faceNormal f1)) (M.faceNormal f2) ≠ 0 :=
        hf2_nz
      have hdet_real : inner ℝ (M.realNormal f2) (crossR (M.realNormal f0) (M.realNormal f1)) ≠ 0 := by
        rw [M.realNormal_eq_smul_faceNormal f0, M.realNormal_eq_smul_faceNormal f1,
          M.realNormal_eq_smul_faceNormal f2]
        rw [crossR_smul_left, crossR_smul_right, crossR_toE3Raw, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_right, real_inner_comm, inner_toE3Raw]
        have hs : (M.scale : ℝ)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt M.scale_pos_real)
        have hnz : (dotZ (crossZ (M.faceNormal f0) (M.faceNormal f1)) (M.faceNormal f2) : ℝ) ≠ 0 := by
          exact_mod_cast hdet_int
        exact mul_ne_zero (mul_ne_zero hs hs)
          (mul_ne_zero (mul_ne_zero hs hs) (mul_ne_zero (mul_ne_zero hs hs) hnz))
      by_contra hall
      push Not at hall
      have h0 := hall f0 hf0_mem
      have h1 := hall f1 hf1_mem
      have h2 := hall f2 hf2_mem
      have hc := cramer_crossR (M.realNormal f2) (M.realNormal f0) (M.realNormal f1) d
      rw [h2, h0, h1, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hc
      exact (smul_eq_zero.mp hc).elim hdet_real hd

/-- On a closed oriented 2-manifold whose normals span `ℝ³`, every nonzero direction has a
strictly positive inner product with some outward face normal. -/
lemma IntMesh.exists_inner_pos (M : IntMesh)
    (hmani : M.checkClosedManifold = true)
    (hspan : M.checkNormalsSpan3 = true)
    {d : E3} (hd : d ≠ 0) :
    ∃ t ∈ M.tris, 0 < inner ℝ (M.realNormal t) d := by
  by_contra hall
  push Not at hall
  have hsum0 : (M.tris.map fun t => inner ℝ (M.realNormal t) d).sum = 0 := by
    have h1 : ∀ l : List (ℕ × ℕ × ℕ),
        (l.map fun t => inner ℝ (M.realNormal t) d).sum = inner ℝ (l.map M.realNormal).sum d := by
      intro l
      induction l with
      | nil => simp
      | cons t ts ih => simp [inner_add_left, ih]
    rw [h1, M.sum_realNormal_eq_zero hmani, inner_zero_left]
  obtain ⟨t0, ht0_mem, ht0_ne⟩ := M.exists_inner_ne_zero_of_span3 hspan hd
  have ht0_lt : inner ℝ (M.realNormal t0) d < 0 := lt_of_le_of_ne (hall t0 ht0_mem) ht0_ne
  have hlt := list_sum_map_lt (fun t => inner ℝ (M.realNormal t) d) (fun _ => 0) M.tris
    hall ⟨t0, ht0_mem, ht0_lt⟩
  have hz : (M.tris.map fun _ => (0 : ℝ)).sum = 0 := by
    induction M.tris <;> simp [*]
  linarith

/-- The closed polyhedron `K = ⋂_{t ∈ tris} {x | ⟪n_t, x⟫ ≤ c_t}`. -/
@[expose] def IntMesh.halfspaceInter (M : IntMesh) : Set E3 :=
  {x : E3 | ∀ t ∈ M.tris, inner ℝ (M.realNormal t) x ≤ M.realOffset t}

/-- Helper: convex combination of 3 points lies in their convex hull. -/
lemma mem_convexHull_triple {A B C y : E3} {la lb lc : ℝ}
    (hla : 0 ≤ la) (hlb : 0 ≤ lb) (hlc : 0 ≤ lc)
    (hsum : la + lb + lc = 1) (hy : la • A + lb • B + lc • C = y) :
    y ∈ convexHull ℝ ({A, B, C} : Set E3) := by
  have hA : A ∈ convexHull ℝ ({A, B, C} : Set E3) := subset_convexHull ℝ _ (by simp)
  have hB : B ∈ convexHull ℝ ({A, B, C} : Set E3) := subset_convexHull ℝ _ (by simp)
  have hC : C ∈ convexHull ℝ ({A, B, C} : Set E3) := subset_convexHull ℝ _ (by simp)
  by_cases hab : la + lb = 0
  · have hla0 : la = 0 := by linarith
    have hlb0 : lb = 0 := by linarith
    have hlc1 : lc = 1 := by linarith
    rw [← hy, hla0, hlb0, hlc1, zero_smul, zero_smul, zero_add, zero_add, one_smul]
    exact hC
  · have hab_pos : 0 < la + lb := lt_of_le_of_ne (by linarith) (Ne.symm hab)
    have hm : (la / (la + lb)) • A + (lb / (la + lb)) • B ∈ convexHull ℝ ({A, B, C} : Set E3) :=
      convex_convexHull ℝ _ hA hB (div_nonneg hla (le_of_lt hab_pos))
        (div_nonneg hlb (le_of_lt hab_pos)) (by field_simp)
    have hy' : (la + lb) • ((la / (la + lb)) • A + (lb / (la + lb)) • B) + lc • C = y := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt hab_pos),
        mul_div_cancel₀ _ (ne_of_gt hab_pos)]
      exact hy
    rw [← hy']
    exact convex_convexHull ℝ _ hm hC (le_of_lt hab_pos) hlc hsum

/-- Helper: given a directed edge `(u, v)` of a triangle in `M.tris`, there exists a triangle
`g ∈ M.tris` containing `u, v` as a reversed edge `(v, u)`, and `g` cannot contain the third
vertex `w` of `(u, v, w)` when `q0` is strictly inside every face. -/
lemma IntMesh.exists_opposite_face (M : IntMesh)
    (hnd : M.verts.Nodup)
    (hval : M.checkTrisValid = true)
    (hq0 : M.checkQ0Inside = true)
    (hmani : M.checkClosedManifold = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    {u v w : ℕ} (hmem : (u, v) ∈ fwdEdges M.tris)
    (hw_lt : w < M.verts.length)
    (hface_eq : crossR (M.pt v - M.pt u) (M.pt w - M.pt u) ≠ 0)
    (hq0_side : inner ℝ (crossR (M.pt v - M.pt u) (M.pt w - M.pt u)) M.q0E3 <
      inner ℝ (crossR (M.pt v - M.pt u) (M.pt w - M.pt u)) (M.pt u)) :
    ∃ g ∈ M.tris,
      inner ℝ (M.realNormal g) (M.pt u) = M.realOffset g ∧
      inner ℝ (M.realNormal g) (M.pt v) = M.realOffset g ∧
      inner ℝ (M.realNormal g) (M.pt w) < M.realOffset g := by
  have hrev : (u, v) ∈ revEdges M.tris := (M.closedManifold_spec hmani).2.mem_iff.mp hmem
  unfold revEdges at hrev
  rw [List.mem_flatMap] at hrev
  obtain ⟨⟨a, b, c⟩, hg_mem, hpair⟩ := hrev
  have hg_off := M.inner_realNormal_eq_realOffset (a, b, c)
  have huv_in : M.pt u ∈ M.triFinset (a, b, c) ∧ M.pt v ∈ M.triFinset (a, b, c) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpair
    simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton]
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hu_eq : inner ℝ (M.realNormal (a, b, c)) (M.pt u) = M.realOffset (a, b, c) := by
    simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at huv_in
    rcases huv_in.1 with h | h | h <;> rw [h]
    · exact hg_off.1
    · exact hg_off.2.1
    · exact hg_off.2.2
  have hv_eq : inner ℝ (M.realNormal (a, b, c)) (M.pt v) = M.realOffset (a, b, c) := by
    simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at huv_in
    rcases huv_in.2 with h | h | h <;> rw [h]
    · exact hg_off.1
    · exact hg_off.2.1
    · exact hg_off.2.2
  have hw_not : M.pt w ∉ M.triFinset (a, b, c) := by
    intro hw_in
    have hval_g := M.trisValid_spec hval hg_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpair
    simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hw_in
    have hw_idx : w = a ∨ w = b ∨ w = c := by
      rcases hw_in with h | h | h
      · exact Or.inl (M.pt_inj_of_nodup hnd hw_lt hval_g.1 h)
      · exact Or.inr (Or.inl (M.pt_inj_of_nodup hnd hw_lt hval_g.2.1 h))
      · exact Or.inr (Or.inr (M.pt_inj_of_nodup hnd hw_lt hval_g.2.2.1 h))
    have hneg_norm : M.realNormal (a, b, c) = -crossR (M.pt v - M.pt u) (M.pt w - M.pt u) := by
      have hneg_cyc : ∀ A B C : E3,
          crossR (B - A) (C - A) = -crossR (A - B) (C - B) := by
        intro A B C
        rw [crossR_sub_sub, crossR_sub_sub, crossR_anticomm B A, crossR_anticomm A C,
          crossR_anticomm C B]
        abel
      have hcyc1 : ∀ A B C : E3, crossR (B - A) (C - A) = crossR (C - B) (A - B) := by
        intro A B C; rw [crossR_sub_sub, crossR_sub_sub]; abel
      have hcyc2 : ∀ A B C : E3, crossR (B - A) (C - A) = crossR (A - C) (B - C) := by
        intro A B C; rw [crossR_sub_sub, crossR_sub_sub]; abel
      have hne_wu : w ≠ u := by
        intro h; rw [h, sub_self, crossR_zero_right] at hface_eq
        exact hface_eq rfl
      have hne_wv : w ≠ v := by
        intro h; rw [h, crossR_self] at hface_eq
        exact hface_eq rfl
      unfold IntMesh.realNormal
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hw_idx with rfl | rfl | rfl
        · exact absurd rfl hne_wv
        · exact absurd rfl hne_wu
        · exact hneg_cyc (M.pt v) (M.pt u) (M.pt w)
      · rcases hw_idx with rfl | rfl | rfl
        · rw [hcyc1]; exact hneg_cyc (M.pt v) (M.pt u) (M.pt w)
        · exact absurd rfl hne_wv
        · exact absurd rfl hne_wu
      · rcases hw_idx with rfl | rfl | rfl
        · exact absurd rfl hne_wu
        · rw [hcyc2]; exact hneg_cyc (M.pt v) (M.pt u) (M.pt w)
        · exact absurd rfl hne_wv
    have hq0_g := M.q0Inside_spec hq0 hg_mem
    rw [← hu_eq, hneg_norm, inner_neg_left, inner_neg_left] at hq0_g
    linarith
  have hw_lt_off : inner ℝ (M.realNormal (a, b, c)) (M.pt w) < M.realOffset (a, b, c) :=
    M.inner_realNormal_lt_of_not_mem_tri (hconv (a, b, c) hg_mem) (M.pt_mem_vertSet hw_lt) hw_not
  exact ⟨(a, b, c), hg_mem, hu_eq, hv_eq, hw_lt_off⟩

/-- Key geometric lemma: if `y ∈ K` lies on the plane of face `t ∈ M.tris`, then
`y ∈ convexHull ℝ (M.triFinset t)`. -/
lemma IntMesh.mem_convexHull_tri_of_mem_K_of_eq (M : IntMesh)
    (hnd : M.verts.Nodup)
    (hval : M.checkTrisValid = true)
    (hq0 : M.checkQ0Inside = true)
    (hmani : M.checkClosedManifold = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ M.tris)
    {y : E3} (hyK : y ∈ M.halfspaceInter)
    (hyeq : inner ℝ (M.realNormal t) y = M.realOffset t) :
    y ∈ convexHull ℝ (M.triFinset t : Set E3) := by
  rcases t with ⟨a, b, c⟩
  obtain ⟨ha, hb, hc, _, _, _⟩ := M.trisValid_spec hval ht
  set A := M.pt a
  set B := M.pt b
  set C := M.pt c
  set n := M.realNormal (a, b, c)
  have hn_ne : n ≠ 0 := M.realNormal_ne_zero_of_q0 hq0 ht
  have hn2_pos : 0 < ‖n‖ ^ 2 := by positivity
  set la := inner ℝ n (crossR (B - y) (C - y)) / ‖n‖ ^ 2
  set lb := inner ℝ n (crossR (C - y) (A - y)) / ‖n‖ ^ 2
  set lc := inner ℝ n (crossR (A - y) (B - y)) / ‖n‖ ^ 2
  have hsum : la + lb + lc = 1 := by
    have hcs := crossR_barycentric_sum A B C y
    have hnn : inner ℝ n n = ‖n‖ ^ 2 := real_inner_self_eq_norm_sq n
    have h1 : inner ℝ n (crossR (B - y) (C - y)) + inner ℝ n (crossR (C - y) (A - y)) +
        inner ℝ n (crossR (A - y) (B - y)) = ‖n‖ ^ 2 := by
      rw [← inner_add_right, ← inner_add_right, hcs]
      exact hnn
    dsimp only [la, lb, lc]
    rw [← add_div, ← add_div, h1, div_self (ne_of_gt hn2_pos)]
  have hcomb : la • A + lb • B + lc • C = y := by
    have hbc := crossR_barycentric_comb A B C y
    have hyA : inner ℝ n (y - A) = 0 := by
      rw [inner_sub_right, hyeq]
      exact sub_self _
    change inner ℝ n (crossR (B - y) (C - y)) • A +
        inner ℝ n (crossR (C - y) (A - y)) • B +
        inner ℝ n (crossR (A - y) (B - y)) • C +
        inner ℝ n (y - A) • n = ‖n‖ ^ 2 • y at hbc
    rw [hyA, zero_smul, add_zero] at hbc
    have h2 : (‖n‖ ^ 2)⁻¹ • (‖n‖ ^ 2 • y) = y := by
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hn2_pos), one_smul]
    rw [← h2, ← hbc, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    simp only [la, lb, lc, div_eq_inv_mul]
  have hnonneg_of_opp : ∀ {lam : ℝ} {P1 P2 P3 : E3} {g : ℕ × ℕ × ℕ},
      g ∈ M.tris →
      inner ℝ (M.realNormal g) P1 = M.realOffset g →
      inner ℝ (M.realNormal g) P2 = M.realOffset g →
      inner ℝ (M.realNormal g) P3 < M.realOffset g →
      inner ℝ (M.realNormal g) y =
        (1 - lam) * M.realOffset g + lam * inner ℝ (M.realNormal g) P3 →
      0 ≤ lam := by
    intro lam P1 P2 P3 g hg _ _ hP3 hgy
    by_contra hlt
    push Not at hlt
    have hy_le := hyK g hg
    nlinarith
  have hq0_t := M.q0Inside_spec hq0 ht
  have hcyc1 : crossR (C - B) (A - B) = n := by
    change crossR (C - B) (A - B) = crossR (B - A) (C - A)
    rw [crossR_sub_sub, crossR_sub_sub]; abel
  have hcyc2 : crossR (A - C) (B - C) = n := by
    change crossR (A - C) (B - C) = crossR (B - A) (C - A)
    rw [crossR_sub_sub, crossR_sub_sub]; abel
  have hoff_eq := M.inner_realNormal_eq_realOffset (a, b, c)
  have hlc : 0 ≤ lc := by
    have hmem_ab : (a, b) ∈ fwdEdges M.tris := by
      unfold fwdEdges; exact List.mem_flatMap.mpr ⟨(a, b, c), ht, by simp⟩
    obtain ⟨g, hg, hga, hgb, hgc⟩ := M.exists_opposite_face hnd hval hq0 hmani hconv hmem_ab hc
      hn_ne hq0_t
    apply hnonneg_of_opp hg hga hgb hgc
    rw [← hcomb, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, hga, hgb, ← add_mul,
      show la + lb = 1 - lc by linarith]
  have hla : 0 ≤ la := by
    have hmem_bc : (b, c) ∈ fwdEdges M.tris := by
      unfold fwdEdges; exact List.mem_flatMap.mpr ⟨(a, b, c), ht, by simp⟩
    have hq0_bc : inner ℝ (crossR (C - B) (A - B)) M.q0E3 <
        inner ℝ (crossR (C - B) (A - B)) B := by
      rw [hcyc1, hoff_eq.2.1]; exact hq0_t
    obtain ⟨g, hg, hgb, hgc, hga⟩ := M.exists_opposite_face hnd hval hq0 hmani hconv hmem_bc ha
      (by rw [hcyc1]; exact hn_ne) hq0_bc
    apply hnonneg_of_opp hg hgb hgc hga
    rw [← hcomb, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, hgb, hgc]
    have h1 : lb + lc = 1 - la := by linarith
    linear_combination h1 * M.realOffset g
  have hlb : 0 ≤ lb := by
    have hmem_ca : (c, a) ∈ fwdEdges M.tris := by
      unfold fwdEdges; exact List.mem_flatMap.mpr ⟨(a, b, c), ht, by simp⟩
    have hq0_ca : inner ℝ (crossR (A - C) (B - C)) M.q0E3 <
        inner ℝ (crossR (A - C) (B - C)) C := by
      rw [hcyc2, hoff_eq.2.2]; exact hq0_t
    obtain ⟨g, hg, hgc, hga, hgb⟩ := M.exists_opposite_face hnd hval hq0 hmani hconv hmem_ca hb
      (by rw [hcyc2]; exact hn_ne) hq0_ca
    apply hnonneg_of_opp hg hgc hga hgb
    rw [← hcomb, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, hgc, hga]
    have h1 : lc + la = 1 - lb := by linarith
    linear_combination h1 * M.realOffset g
  have htri_set : (M.triFinset (a, b, c) : Set E3) = {A, B, C} := by
    simp [IntMesh.triFinset, A, B, C]
  rw [htri_set]
  exact mem_convexHull_triple hla hlb hlc hsum hcomb

/-- Ray shooting from `q0E3` in any nonzero direction `d` hits a face triangle of `M` inside `K`. -/
lemma IntMesh.ray_hits_face (M : IntMesh)
    (hnd : M.verts.Nodup)
    (hval : M.checkTrisValid = true)
    (hq0 : M.checkQ0Inside = true)
    (hmani : M.checkClosedManifold = true)
    (hspan : M.checkNormalsSpan3 = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    {d : E3} (hd : d ≠ 0) :
    ∃ t_star ∈ M.tris, ∃ s : ℝ, 0 < s ∧
      0 < inner ℝ (M.realNormal t_star) d ∧
      M.q0E3 + s • d ∈ M.halfspaceInter ∧
      inner ℝ (M.realNormal t_star) (M.q0E3 + s • d) = M.realOffset t_star ∧
      M.q0E3 + s • d ∈ convexHull ℝ (M.triFinset t_star : Set E3) := by
  classical
  let posFin : Finset (ℕ × ℕ × ℕ) := M.tris.toFinset.filter (fun t => 0 < inner ℝ (M.realNormal t) d)
  have hpos_ne : posFin.Nonempty := by
    obtain ⟨t0, ht0, hlt⟩ := M.exists_inner_pos hmani hspan hd
    exact ⟨t0, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht0, hlt⟩⟩
  let hitTime : (ℕ × ℕ × ℕ) → ℝ :=
    fun t => (M.realOffset t - inner ℝ (M.realNormal t) M.q0E3) / inner ℝ (M.realNormal t) d
  obtain ⟨t_star, ht_star_mem, ht_star_min⟩ := Finset.exists_min_image posFin hitTime hpos_ne
  have ht_star_tris : t_star ∈ M.tris :=
    List.mem_toFinset.mp (Finset.mem_filter.mp ht_star_mem).1
  have ht_star_pos_d : 0 < inner ℝ (M.realNormal t_star) d :=
    (Finset.mem_filter.mp ht_star_mem).2
  set s := hitTime t_star
  have hs_pos : 0 < s :=
    div_pos (sub_pos.mpr (M.q0Inside_spec hq0 ht_star_tris)) ht_star_pos_d
  have hyK : M.q0E3 + s • d ∈ M.halfspaceInter := by
    intro t ht
    rw [inner_add_right, real_inner_smul_right]
    by_cases htd : 0 < inner ℝ (M.realNormal t) d
    · have ht_posFin : t ∈ posFin := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht, htd⟩
      have hs_le : s ≤ hitTime t := ht_star_min t ht_posFin
      have hmul : s * inner ℝ (M.realNormal t) d ≤ M.realOffset t - inner ℝ (M.realNormal t) M.q0E3 :=
        (le_div_iff₀ htd).mp hs_le
      linarith
    · push Not at htd
      have hq := M.q0Inside_spec hq0 ht
      nlinarith
  have hyeq : inner ℝ (M.realNormal t_star) (M.q0E3 + s • d) = M.realOffset t_star := by
    rw [inner_add_right, real_inner_smul_right]
    dsimp only [s, hitTime]
    rw [div_mul_cancel₀ _ (ne_of_gt ht_star_pos_d)]
    ring
  have hy_tri := M.mem_convexHull_tri_of_mem_K_of_eq hnd hval hq0 hmani hconv ht_star_tris hyK hyeq
  exact ⟨t_star, ht_star_tris, s, hs_pos, ht_star_pos_d, hyK, hyeq, hy_tri⟩

/-- The convex hull of `M.vertSet` equals the closed half-space intersection `M.halfspaceInter`. -/
theorem IntMesh.convexHull_eq_halfspaceInter (M : IntMesh)
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true) :
    convexHull ℝ (M.vertSet : Set E3) = M.halfspaceInter := by
  simp only [IntMesh.checkStructure, Bool.and_eq_true, decide_eq_true_eq] at hstruct
  obtain ⟨⟨⟨⟨⟨⟨_, hdist⟩, hval⟩, hq0⟩, hmani⟩, _⟩, hspan⟩ := hstruct
  have hnd := M.verts_nodup_of_check hdist
  apply Set.Subset.antisymm
  · apply convexHull_min
    · intro p hp t ht
      exact M.inner_realNormal_le_of_check (hconv t ht) hp
    · intro x hx y hy a b ha hb hab t ht
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      exact convex_comb_le ha hb hab (hx t ht) (hy t ht)
  · have he3_ne : e₃ ≠ 0 := by
      intro h
      have h2 : e₃ 2 = 0 := by rw [h]; rfl
      simp [e₃] at h2
    have htri_sub : ∀ t ∈ M.tris, convexHull ℝ (M.triFinset t : Set E3) ⊆
        convexHull ℝ (M.vertSet : Set E3) := by
      intro t ht
      apply convexHull_mono
      have hf := M.isFace_of_check hnd hval ht (hconv t ht)
      exact Finset.coe_subset.mpr hf.1
    obtain ⟨t1, ht1, s1, hs1_pos, _, _, _, hy1⟩ :=
      M.ray_hits_face hnd hval hq0 hmani hspan hconv he3_ne
    obtain ⟨t2, ht2, s2, hs2_pos, _, _, _, hy2⟩ :=
      M.ray_hits_face hnd hval hq0 hmani hspan hconv (neg_ne_zero.mpr he3_ne)
    have hq0_mem : M.q0E3 ∈ convexHull ℝ (M.vertSet : Set E3) := by
      have h1 := htri_sub t1 ht1 hy1
      have h2 := htri_sub t2 ht2 hy2
      have hsum_pos : 0 < s1 + s2 := by linarith
      have hcomb : (s2 / (s1 + s2)) • (M.q0E3 + s1 • e₃) +
          (s1 / (s1 + s2)) • (M.q0E3 + s2 • (-e₃)) = M.q0E3 := by
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_neg]
        have hcoeff : s2 / (s1 + s2) * s1 = s1 / (s1 + s2) * s2 := by ring
        have hsum1 : s2 / (s1 + s2) + s1 / (s1 + s2) = 1 := by field_simp; ring
        calc (s2 / (s1 + s2)) • M.q0E3 + (s2 / (s1 + s2) * s1) • e₃ +
              ((s1 / (s1 + s2)) • M.q0E3 + -((s1 / (s1 + s2) * s2) • e₃))
            = (s2 / (s1 + s2) + s1 / (s1 + s2)) • M.q0E3 +
              ((s2 / (s1 + s2) * s1) • e₃ + -((s2 / (s1 + s2) * s1) • e₃)) := by
                rw [add_smul, hcoeff]; abel
          _ = M.q0E3 := by rw [hsum1, one_smul, add_neg_cancel, add_zero]
      rw [← hcomb]
      exact convex_convexHull ℝ _ h1 h2 (div_nonneg (le_of_lt hs2_pos) (le_of_lt hsum_pos))
        (div_nonneg (le_of_lt hs1_pos) (le_of_lt hsum_pos)) (by field_simp; ring)
    intro x hx
    by_cases hxq : x = M.q0E3
    · rw [hxq]; exact hq0_mem
    · set d := x - M.q0E3
      have hd : d ≠ 0 := sub_ne_zero.mpr hxq
      obtain ⟨t_star, ht_star, s, hs_pos, htd_pos, _, hyeq, hy_tri⟩ :=
        M.ray_hits_face hnd hval hq0 hmani hspan hconv hd
      have hy_mem := htri_sub t_star ht_star hy_tri
      have hs_ge1 : 1 ≤ s := by
        have hxt := hx t_star ht_star
        have h1 : inner ℝ (M.realNormal t_star) x =
            inner ℝ (M.realNormal t_star) M.q0E3 + inner ℝ (M.realNormal t_star) d := by
          rw [← inner_add_right]; congr 1; dsimp [d]; abel
        rw [inner_add_right, real_inner_smul_right] at hyeq
        nlinarith
      have hcomb : (1 - s⁻¹) • M.q0E3 + s⁻¹ • (M.q0E3 + s • d) = x := by
        rw [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt hs_pos), one_smul, sub_smul, one_smul]
        dsimp [d]
        abel
      rw [← hcomb]
      exact convex_convexHull ℝ _ hq0_mem hy_mem
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ hs_ge1))
        (inv_nonneg.mpr (le_of_lt hs_pos))
        (by ring)

/-- `M.q0E3` lies in the topological interior of `convexHull ℝ M.vertSet`. -/
lemma IntMesh.q0E3_mem_interior (M : IntMesh)
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true) :
    M.q0E3 ∈ interior (convexHull ℝ (M.vertSet : Set E3)) := by
  have hK := M.convexHull_eq_halfspaceInter hstruct hconv
  simp only [IntMesh.checkStructure, Bool.and_eq_true, decide_eq_true_eq] at hstruct
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hq0⟩, _⟩, _⟩, _⟩ := hstruct
  let U : Set E3 := ⋂ t ∈ M.tris.toFinset, {x : E3 | inner ℝ (M.realNormal t) x < M.realOffset t}
  have hU_open : IsOpen U := by
    apply isOpen_biInter_finset
    intro t _
    exact isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hU_sub : U ⊆ convexHull ℝ (M.vertSet : Set E3) := by
    rw [hK]
    intro x hx t ht
    exact le_of_lt (Set.mem_iInter₂.mp hx t (List.mem_toFinset.mpr ht))
  have hq0_U : M.q0E3 ∈ U := by
    refine Set.mem_iInter₂.mpr ?_
    intro t ht
    exact M.q0Inside_spec hq0 (List.mem_toFinset.mp ht)
  exact mem_interior.mpr ⟨U, hU_sub, hU_open, hq0_U⟩

/-- **Main Generic Polytope Theorem (chunk-friendly):**
If `M.checkStructure = true` and every triangle of `M` satisfies `checkFaceConvexAt`, then
`M.vertSet` is a strictly convex triangulated polyhedron (`IsTriangulatedPolytope`). -/
theorem IntMesh.isTriangulatedPolytope_of_checks (M : IntMesh)
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true) :
    IsTriangulatedPolytope M.vertSet := by
  have hK := M.convexHull_eq_halfspaceInter hstruct hconv
  have hq0_int := M.q0E3_mem_interior hstruct hconv
  simp only [IntMesh.checkStructure, Bool.and_eq_true, decide_eq_true_eq] at hstruct
  obtain ⟨⟨⟨⟨⟨⟨_, hdist⟩, hval⟩, hq0⟩, hmani⟩, hdeg⟩, _⟩ := hstruct
  have hnd := M.verts_nodup_of_check hdist
  refine ⟨M.mem_extremePoints_of_checks hnd hval hmani hdeg hconv, ⟨M.q0E3, hq0_int⟩, ?_⟩
  intro x hx
  have hK_closed : IsClosed M.halfspaceInter := by
    have heq : M.halfspaceInter =
        ⋂ t ∈ M.tris.toFinset, {y : E3 | inner ℝ (M.realNormal t) y ≤ M.realOffset t} := by
      ext y
      simp [IntMesh.halfspaceInter]
    rw [heq]
    apply isClosed_biInter
    intro t _
    exact isClosed_le (continuous_const.inner continuous_id) continuous_const
  rw [hK, frontier, hK_closed.closure_eq] at hx
  obtain ⟨hxK, hx_nint⟩ := hx
  let U : Set E3 := ⋂ t ∈ M.tris.toFinset, {y : E3 | inner ℝ (M.realNormal t) y < M.realOffset t}
  have hU_open : IsOpen U :=
    isOpen_biInter_finset fun t _ => isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hU_sub : U ⊆ M.halfspaceInter := fun y hy t ht =>
    le_of_lt (Set.mem_iInter₂.mp hy t (List.mem_toFinset.mpr ht))
  have hx_notU : x ∉ U := fun hxU => hx_nint (mem_interior.mpr ⟨U, hU_sub, hU_open, hxU⟩)
  have hex : ∃ t ∈ M.tris, ¬ inner ℝ (M.realNormal t) x < M.realOffset t := by
    by_contra hall
    push Not at hall
    exact hx_notU (Set.mem_iInter₂.mpr fun t ht => hall t (List.mem_toFinset.mp ht))
  obtain ⟨t, ht, hge⟩ := hex
  have hyeq : inner ℝ (M.realNormal t) x = M.realOffset t :=
    le_antisymm (hxK t ht) (not_lt.mp hge)
  exact ⟨M.triFinset t, M.isFace_of_check hnd hval ht (hconv t ht),
    M.mem_convexHull_tri_of_mem_K_of_eq hnd hval hq0 hmani hconv ht hxK hyeq⟩

/-- One-shot version of `isTriangulatedPolytope_of_checks` for small/medium meshes. -/
theorem IntMesh.isTriangulatedPolytope_of_checkAll (M : IntMesh) (h : M.checkAll = true) :
    IsTriangulatedPolytope M.vertSet := by
  simp only [IntMesh.checkAll, Bool.and_eq_true] at h
  exact M.isTriangulatedPolytope_of_checks h.1 (checkFacesConvexSlice_spec M M.tris h.2)

/-- Every valid closed manifold mesh with spanning normals has at least 4 distinct vertices. -/
lemma IntMesh.four_le_vertSet_card (M : IntMesh)
    (hnd : M.verts.Nodup)
    (hval : M.checkTrisValid = true)
    (hq0 : M.checkQ0Inside = true)
    (hmani : M.checkClosedManifold = true)
    (hspan : M.checkNormalsSpan3 = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true) :
    4 ≤ M.vertSet.card := by
  cases htris : M.tris with
  | nil => simp [IntMesh.checkNormalsSpan3, htris] at hspan
  | cons f0 rest =>
    rcases f0 with ⟨a, b, c'⟩
    have hf0 : (a, b, c') ∈ M.tris := by rw [htris]; exact List.mem_cons_self ..
    obtain ⟨ha, hb, hc', hab, hbc', hca'⟩ := M.trisValid_spec hval hf0
    have hmem_ab : (a, b) ∈ fwdEdges M.tris := by
      unfold fwdEdges; exact List.mem_flatMap.mpr ⟨(a, b, c'), hf0, by simp⟩
    have hne0 : crossR (M.pt b - M.pt a) (M.pt c' - M.pt a) ≠ 0 := by
      simpa [IntMesh.realNormal] using M.realNormal_ne_zero_of_q0 hq0 hf0
    have hq0_side : inner ℝ (crossR (M.pt b - M.pt a) (M.pt c' - M.pt a)) M.q0E3 <
        inner ℝ (crossR (M.pt b - M.pt a) (M.pt c' - M.pt a)) (M.pt a) := by
      simpa [IntMesh.realNormal, IntMesh.realOffset] using M.q0Inside_spec hq0 hf0
    obtain ⟨⟨ga, gb, gc⟩, hg, _, _, hgc_lt⟩ := M.exists_opposite_face hnd hval hq0 hmani hconv
      (u := a) (v := b) (w := c') hmem_ab hc' hne0 hq0_side
    obtain ⟨hga_lt, hgb_lt, hgc_lt', hgab, hgbc, hgca⟩ := M.trisValid_spec hval hg
    have hg_off := M.inner_realNormal_eq_realOffset (ga, gb, gc)
    have hne_c1 : ga ≠ c' := fun h => by subst h; linarith [hg_off.1]
    have hne_c2 : gb ≠ c' := fun h => by subst h; linarith [hg_off.2.1]
    have hne_c3 : gc ≠ c' := fun h => by subst h; linarith [hg_off.2.2]
    have h4 : ∃ d < M.verts.length, d ≠ a ∧ d ≠ b ∧ d ≠ c' := by
      by_cases h1 : ga ≠ a ∧ ga ≠ b
      · exact ⟨ga, hga_lt, h1.1, h1.2, hne_c1⟩
      · by_cases h2 : gb ≠ a ∧ gb ≠ b
        · exact ⟨gb, hgb_lt, h2.1, h2.2, hne_c2⟩
        · by_cases h3 : gc ≠ a ∧ gc ≠ b
          · exact ⟨gc, hgc_lt', h3.1, h3.2, hne_c3⟩
          · push Not at h1 h2 h3
            omega
    obtain ⟨d, hd_lt, hda, hdb, hdc⟩ := h4
    have hne : ∀ {i j}, i < M.verts.length → j < M.verts.length → i ≠ j → M.pt i ≠ M.pt j :=
      fun hi hj hij heq => hij (M.pt_inj_of_nodup hnd hi hj heq)
    classical
    have hsub4 : ({M.pt a, M.pt b, M.pt c', M.pt d} : Finset E3) ⊆ M.vertSet := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact M.pt_mem_vertSet ha
      · exact M.pt_mem_vertSet hb
      · exact M.pt_mem_vertSet hc'
      · exact M.pt_mem_vertSet hd_lt
    have hcard4 : ({M.pt a, M.pt b, M.pt c', M.pt d} : Finset E3).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne hc' hd_lt hdc.symm]
      · simp [hne hb hc' hbc', hne hb hd_lt hdb.symm]
      · simp [hne ha hb hab, hne ha hc' hca'.symm, hne ha hd_lt hda.symm]
    rw [← hcard4]
    exact Finset.card_le_card hsub4

/-- Exact characterization `faces M.vertSet = M.faceFinsets`. -/
theorem IntMesh.faces_eq_faceFinsets_of_checks (M : IntMesh)
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true) :
    faces M.vertSet = M.faceFinsets := by
  classical
  have hK := M.convexHull_eq_halfspaceInter hstruct hconv
  simp only [IntMesh.checkStructure, Bool.and_eq_true, decide_eq_true_eq] at hstruct
  obtain ⟨⟨⟨⟨⟨⟨_, hdist⟩, hval⟩, hq0⟩, hmani⟩, _⟩, hspan⟩ := hstruct
  have hnd := M.verts_nodup_of_check hdist
  have h4card := M.four_le_vertSet_card hnd hval hq0 hmani hspan hconv
  ext T
  constructor
  · intro hT
    have hT_face : IsFace M.vertSet T := (Finset.mem_filter.mp hT).2
    obtain ⟨hT_sub, hT_card, n, c, hT_eq, hT_lt⟩ := hT_face
    obtain ⟨p1, p2, p3, hp12, hp13, hp23, rfl⟩ := Finset.card_eq_three.mp hT_card
    set x0 : E3 := (1 / 3 : ℝ) • p1 + (1 / 3 : ℝ) • p2 + (1 / 3 : ℝ) • p3
    have hx0_tri : x0 ∈ convexHull ℝ (({p1, p2, p3} : Finset E3) : Set E3) := by
      have hset : (({p1, p2, p3} : Finset E3) : Set E3) = {p1, p2, p3} := by simp
      rw [hset]
      exact mem_convexHull_triple (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
    have hx0_conv : x0 ∈ convexHull ℝ (M.vertSet : Set E3) :=
      convexHull_mono (Finset.coe_subset.mpr hT_sub) hx0_tri
    have hx0_K : x0 ∈ M.halfspaceInter := hK ▸ hx0_conv
    have hn_ne : n ≠ 0 := by
      intro hn0
      have hc0 : c = 0 := by
        have := hT_eq p1 (by simp)
        rw [hn0, inner_zero_left] at this
        exact this.symm
      have hS_sub_T : M.vertSet ⊆ {p1, p2, p3} := by
        intro q hq
        by_contra hqnot
        have hlt := hT_lt q hq hqnot
        rw [hn0, inner_zero_left, hc0] at hlt
        exact lt_irrefl 0 hlt
      have h3card : M.vertSet.card ≤ 3 :=
        (Finset.card_le_card hS_sub_T).trans (by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hp23]
          · simp [hp12, hp13])
      omega
    have hx0_nint : x0 ∉ interior (convexHull ℝ (M.vertSet : Set E3)) := by
      intro hx0_in
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x0 hx0_in
      set y := x0 + (ε / (2 * ‖n‖)) • n
      have hy_ball : y ∈ Metric.ball x0 ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y - x0 = (ε / (2 * ‖n‖)) • n := by simp [y]
        rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
        have : ε / (2 * ‖n‖) * ‖n‖ = ε / 2 := by field_simp
        linarith
      have hy_conv : y ∈ convexHull ℝ (M.vertSet : Set E3) := interior_subset (hball hy_ball)
      have hy_le : inner ℝ n y ≤ c := by
        have hsub : convexHull ℝ (M.vertSet : Set E3) ⊆ {z : E3 | inner ℝ n z ≤ c} := by
          apply convexHull_min
          · intro q hq
            by_cases hqT : q ∈ ({p1, p2, p3} : Finset E3)
            · exact le_of_eq (hT_eq q hqT)
            · exact le_of_lt (hT_lt q hq hqT)
          · intro u hu v hv a b ha hb hab
            simp only [Set.mem_ofPred_eq] at hu hv ⊢
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
            exact convex_comb_le ha hb hab hu hv
        exact hsub hy_conv
      have hx0_eq : inner ℝ n x0 = c := by
        simp only [x0, inner_add_right, real_inner_smul_right]
        rw [hT_eq p1 (by simp), hT_eq p2 (by simp), hT_eq p3 (by simp)]
        ring
      have hy_gt : c < inner ℝ n y := by
        dsimp only [y]
        rw [inner_add_right, real_inner_smul_right, hx0_eq, real_inner_self_eq_norm_sq]
        have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
        have : 0 < ε / (2 * ‖n‖) * ‖n‖ ^ 2 := by positivity
        linarith
      linarith
    let U : Set E3 := ⋂ t ∈ M.tris.toFinset, {y : E3 | inner ℝ (M.realNormal t) y < M.realOffset t}
    have hU_open : IsOpen U :=
      isOpen_biInter_finset fun t _ => isOpen_lt (continuous_const.inner continuous_id) continuous_const
    have hU_sub : U ⊆ convexHull ℝ (M.vertSet : Set E3) := by
      rw [hK]
      exact fun y hy t ht => le_of_lt (Set.mem_iInter₂.mp hy t (List.mem_toFinset.mpr ht))
    have hx0_notU : x0 ∉ U := fun h => hx0_nint (mem_interior.mpr ⟨U, hU_sub, hU_open, h⟩)
    have hex : ∃ t ∈ M.tris, ¬ inner ℝ (M.realNormal t) x0 < M.realOffset t := by
      by_contra hall
      push Not at hall
      exact hx0_notU (Set.mem_iInter₂.mpr fun t ht => hall t (List.mem_toFinset.mp ht))
    obtain ⟨t, ht, hge⟩ := hex
    have hx0_t : inner ℝ (M.realNormal t) x0 = M.realOffset t :=
      le_antisymm (hx0_K t ht) (not_lt.mp hge)
    have hp1_le := M.inner_realNormal_le_of_check (hconv t ht)
      (hT_sub (show p1 ∈ ({p1, p2, p3} : Finset E3) by simp))
    have hp2_le := M.inner_realNormal_le_of_check (hconv t ht)
      (hT_sub (show p2 ∈ ({p1, p2, p3} : Finset E3) by simp))
    have hp3_le := M.inner_realNormal_le_of_check (hconv t ht)
      (hT_sub (show p3 ∈ ({p1, p2, p3} : Finset E3) by simp))
    simp only [x0, inner_add_right, real_inner_smul_right] at hx0_t
    have hp1_eq : inner ℝ (M.realNormal t) p1 = M.realOffset t := by linarith
    have hp2_eq : inner ℝ (M.realNormal t) p2 = M.realOffset t := by linarith
    have hp3_eq : inner ℝ (M.realNormal t) p3 = M.realOffset t := by linarith
    have hmem_of_eq : ∀ p ∈ M.vertSet, inner ℝ (M.realNormal t) p = M.realOffset t →
        p ∈ M.triFinset t := by
      intro p hp hpeq
      by_contra hnot
      linarith [M.inner_realNormal_lt_of_not_mem_tri (hconv t ht) hp hnot]
    have hsub_tf : ({p1, p2, p3} : Finset E3) ⊆ M.triFinset t := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hp_eq | hp_eq | hp_eq
      · rw [hp_eq]; exact hmem_of_eq p1 (hT_sub (by simp)) hp1_eq
      · rw [hp_eq]; exact hmem_of_eq p2 (hT_sub (by simp)) hp2_eq
      · rw [hp_eq]; exact hmem_of_eq p3 (hT_sub (by simp)) hp3_eq
    have hcard_tf : (M.triFinset t).card = 3 := (M.isFace_of_check hnd hval ht (hconv t ht)).2.1
    have hcard_T : ({p1, p2, p3} : Finset E3).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hp23]
      · simp [hp12, hp13]
    have heq_T : ({p1, p2, p3} : Finset E3) = M.triFinset t :=
      Finset.eq_of_subset_of_card_le hsub_tf (by omega)
    rw [heq_T]
    unfold IntMesh.faceFinsets
    exact List.mem_toFinset.mpr (List.mem_map_of_mem ht)
  · intro hT
    unfold IntMesh.faceFinsets at hT
    rw [List.mem_toFinset, List.mem_map] at hT
    obtain ⟨t, ht, rfl⟩ := hT
    have hf := M.isFace_of_check hnd hval ht (hconv t ht)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hf.1, hf⟩

/-- One-shot `faces M.vertSet = M.faceFinsets`. -/
theorem IntMesh.faces_eq_faceFinsets_of_checkAll (M : IntMesh) (h : M.checkAll = true) :
    faces M.vertSet = M.faceFinsets := by
  simp only [IntMesh.checkAll, Bool.and_eq_true] at h
  exact M.faces_eq_faceFinsets_of_checks h.1 (checkFacesConvexSlice_spec M M.tris h.2)

lemma count_fwdEdges_ge_two_of_ne_idx (e : ℕ × ℕ) :
    ∀ (l : List (ℕ × ℕ × ℕ)) (p q : ℕ) (hp : p < l.length) (hq : q < l.length),
      p ≠ q →
      e ∈ [(l[p].1, l[p].2.1), (l[p].2.1, l[p].2.2), (l[p].2.2, l[p].1)] →
      e ∈ [(l[q].1, l[q].2.1), (l[q].2.1, l[q].2.2), (l[q].2.2, l[q].1)] →
      2 ≤ (fwdEdges l).count e
  | [], p, _, hp, _, _, _, _ => by simp at hp
  | x :: xs, 0, 0, _, _, hpq, _, _ => absurd rfl hpq
  | x :: xs, 0, q' + 1, _, hq, _, hep, heq' => by
    have hcons : fwdEdges (x :: xs) = [(x.1, x.2.1), (x.2.1, x.2.2), (x.2.2, x.1)] ++ fwdEdges xs := rfl
    rw [hcons, List.count_append]
    have h1 : 1 ≤ ([(x.1, x.2.1), (x.2.1, x.2.2), (x.2.2, x.1)] : List (ℕ × ℕ)).count e :=
      List.count_pos_iff.mpr (by simpa using hep)
    have h2 : 1 ≤ (fwdEdges xs).count e :=
      List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨xs[q']'(Nat.lt_of_succ_lt_succ hq),
        List.getElem_mem _, by simpa using heq'⟩)
    omega
  | x :: xs, p' + 1, 0, hp, _, _, hep, heq' => by
    have hcons : fwdEdges (x :: xs) = [(x.1, x.2.1), (x.2.1, x.2.2), (x.2.2, x.1)] ++ fwdEdges xs := rfl
    rw [hcons, List.count_append]
    have h1 : 1 ≤ ([(x.1, x.2.1), (x.2.1, x.2.2), (x.2.2, x.1)] : List (ℕ × ℕ)).count e :=
      List.count_pos_iff.mpr (by simpa using heq')
    have h2 : 1 ≤ (fwdEdges xs).count e :=
      List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨xs[p']'(Nat.lt_of_succ_lt_succ hp),
        List.getElem_mem _, by simpa using hep⟩)
    omega
  | x :: xs, p' + 1, q' + 1, hp, hq, hpq, hep, heq' => by
    have hcons : fwdEdges (x :: xs) = [(x.1, x.2.1), (x.2.1, x.2.2), (x.2.2, x.1)] ++ fwdEdges xs := rfl
    rw [hcons, List.count_append]
    have ih := count_fwdEdges_ge_two_of_ne_idx e xs p' q'
      (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ hq)
      (fun h => hpq (congrArg Nat.succ h)) (by simpa using hep) (by simpa using heq')
    omega

/-- Distinct list positions in `M.tris` yield distinct `triFinset`s (hence `(faces S).card = M.tris.length`). -/
lemma IntMesh.map_triFinset_nodup (M : IntMesh)
    (hnd : M.verts.Nodup)
    (hval : M.checkTrisValid = true)
    (hq0 : M.checkQ0Inside = true)
    (hmani : M.checkClosedManifold = true) :
    (M.tris.map M.triFinset).Nodup := by
  have hfwd_nd : (fwdEdges M.tris).Nodup := (M.closedManifold_spec hmani).1
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at heq
  by_contra hij
  have hij_ne : i ≠ j := fun h => hij (Fin.ext h)
  have ht1 : M.tris[i]'hi ∈ M.tris := List.getElem_mem hi
  have ht2 : M.tris[j]'hj ∈ M.tris := List.getElem_mem hj
  rcases ht1_eq : M.tris[i]'hi with ⟨a1, b1, c1⟩
  rcases ht2_eq : M.tris[j]'hj with ⟨a2, b2, c2⟩
  rw [ht1_eq] at ht1 heq
  rw [ht2_eq] at ht2 heq
  obtain ⟨ha1, hb1, hc1, hab1, hbc1, hca1⟩ := M.trisValid_spec hval ht1
  obtain ⟨ha2, hb2, hc2, hab2, hbc2, hca2⟩ := M.trisValid_spec hval ht2
  have hmem_idx : ∀ x, x < M.verts.length →
      (M.pt x ∈ M.triFinset (a1, b1, c1) ↔ x = a1 ∨ x = b1 ∨ x = c1) := by
    intro x hx
    simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (M.pt_inj_of_nodup hnd hx ha1 h)
      · exact Or.inr (Or.inl (M.pt_inj_of_nodup hnd hx hb1 h))
      · exact Or.inr (Or.inr (M.pt_inj_of_nodup hnd hx hc1 h))
    · rintro (rfl | rfl | rfl) <;> tauto
  have ha2_in : a2 = a1 ∨ a2 = b1 ∨ a2 = c1 :=
    (hmem_idx a2 ha2).mp (heq ▸ by simp [IntMesh.triFinset])
  have hb2_in : b2 = a1 ∨ b2 = b1 ∨ b2 = c1 :=
    (hmem_idx b2 hb2).mp (heq ▸ by simp [IntMesh.triFinset])
  have hc2_in : c2 = a1 ∨ c2 = b1 ∨ c2 = c1 :=
    (hmem_idx c2 hc2).mp (heq ▸ by simp [IntMesh.triFinset])
  have hno_shared_edge : ∀ e : ℕ × ℕ,
      e ∈ [(a1, b1), (b1, c1), (c1, a1)] → e ∉ [(a2, b2), (b2, c2), (c2, a2)] := by
    intro e he1 he2
    have hge2 := count_fwdEdges_ge_two_of_ne_idx e M.tris i j hi hj hij_ne
      (by simpa [ht1_eq] using he1) (by simpa [ht2_eq] using he2)
    have hle1 := List.nodup_iff_count_le_one.mp hfwd_nd e
    omega
  have hno_opp : M.realNormal (a2, b2, c2) ≠ -M.realNormal (a1, b1, c1) := by
    intro hneg
    have hq1 := M.q0Inside_spec hq0 ht1
    have hq2 := M.q0Inside_spec hq0 ht2
    have ha2_off : inner ℝ (M.realNormal (a1, b1, c1)) (M.pt a2) = M.realOffset (a1, b1, c1) := by
      have h1 := M.inner_realNormal_eq_realOffset (a1, b1, c1)
      rcases ha2_in with h | h | h <;> rw [h]
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2
    unfold IntMesh.realOffset at hq2
    rw [hneg, inner_neg_left, inner_neg_left, ha2_off] at hq2
    linarith
  have hopp_perm : ∀ A B C : E3,
      crossR (C - A) (B - A) = -crossR (B - A) (C - A) ∧
      crossR (A - B) (C - B) = -crossR (B - A) (C - A) ∧
      crossR (B - C) (A - C) = -crossR (B - A) (C - A) := by
    intro A B C
    refine ⟨crossR_anticomm _ _, ?_, ?_⟩ <;>
      (rw [crossR_sub_sub, crossR_sub_sub, crossR_anticomm B A,
        crossR_anticomm A C, crossR_anticomm C B]; abel)
  rcases ha2_in with ha2_eq | ha2_eq | ha2_eq <;>
    rcases hb2_in with hb2_eq | hb2_eq | hb2_eq <;>
    rcases hc2_in with hc2_eq | hc2_eq | hc2_eq
  all_goals first
    | exact hab2 (ha2_eq.trans hb2_eq.symm)
    | exact hbc2 (hb2_eq.trans hc2_eq.symm)
    | exact hca2 (hc2_eq.trans ha2_eq.symm)
    | (apply hno_shared_edge (a1, b1) (by simp); simp [ha2_eq, hb2_eq, hc2_eq]; done)
    | (apply hno_shared_edge (b1, c1) (by simp); simp [ha2_eq, hb2_eq, hc2_eq]; done)
    | (apply hno_shared_edge (c1, a1) (by simp); simp [ha2_eq, hb2_eq, hc2_eq]; done)
    | (apply hno_opp; rw [ha2_eq, hb2_eq, hc2_eq]; unfold IntMesh.realNormal;
       first | exact (hopp_perm _ _ _).1 | exact (hopp_perm _ _ _).2.1 | exact (hopp_perm _ _ _).2.2)

/-- Exact face count `(faces M.vertSet).card = M.tris.length`. -/
theorem IntMesh.faces_card_of_checks (M : IntMesh)
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true) :
    (faces M.vertSet).card = M.tris.length := by
  rw [M.faces_eq_faceFinsets_of_checks hstruct hconv]
  simp only [IntMesh.checkStructure, Bool.and_eq_true, decide_eq_true_eq] at hstruct
  obtain ⟨⟨⟨⟨⟨⟨_, hdist⟩, hval⟩, hq0⟩, hmani⟩, _⟩, _⟩ := hstruct
  have hnd := M.verts_nodup_of_check hdist
  have hnd_f := M.map_triFinset_nodup hnd hval hq0 hmani
  unfold IntMesh.faceFinsets
  rw [List.toFinset_card_of_nodup hnd_f, List.length_map]

/-- One-shot exact face count. -/
theorem IntMesh.faces_card_of_checkAll (M : IntMesh) (h : M.checkAll = true) :
    (faces M.vertSet).card = M.tris.length := by
  simp only [IntMesh.checkAll, Bool.and_eq_true] at h
  exact M.faces_card_of_checks h.1 (checkFacesConvexSlice_spec M M.tris h.2)

/-! ## 6. Connected Development Existence -/

/-- Two faces are dual-adjacent when they share at least two distinct vertices (an edge). -/
@[expose] def DualAdj (T T' : Finset E3) : Prop :=
  ∃ p q, p ≠ q ∧ p ∈ T ∧ q ∈ T ∧ p ∈ T' ∧ q ∈ T'

/-- Dual adjacency graph connectivity of a face family `F`. -/
@[expose] def IsDualConnected (F : Finset (Finset E3)) : Prop :=
  ∀ T ∈ F, ∀ T' ∈ F,
    Relation.ReflTransGen (fun A B => A ∈ F ∧ B ∈ F ∧ DualAdj A B) T T'

/-- 90-degree counterclockwise rotation in `E2`. -/
@[expose] noncomputable def rot90E2 (v : E2) : E2 :=
  WithLp.toLp 2 (fun i : Fin 2 =>
    match i with
    | ⟨0, _⟩ => -(v 1)
    | ⟨1, _⟩ => v 0)

lemma inner_E2 (u v : E2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma norm_sq_E2 (u : E2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_E2]
  ring

lemma norm_rot90E2 (v : E2) : ‖rot90E2 v‖ = ‖v‖ := by
  have hsq : ‖rot90E2 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_E2, norm_sq_E2]
    simp [rot90E2]
    ring
  nlinarith [norm_nonneg (rot90E2 v), norm_nonneg v]

lemma inner_rot90E2 (v : E2) : inner ℝ v (rot90E2 v) = 0 := by
  rw [inner_E2]
  simp [rot90E2]
  ring

/-- Given two points `P₂, Q₂ ∈ E2` at distance `dist p q` (with `p ≠ q`), compute the planar
placement of a third point `r ∈ E3` preserving distances to `p` and `q`. -/
@[expose] noncomputable def hingeThirdPt (P₂ Q₂ : E2) (p q r : E3) : E2 :=
  let L := ‖q - p‖
  let e₁ := L⁻¹ • (Q₂ - P₂)
  let e₂ := rot90E2 e₁
  let u := L⁻¹ • (q - p)
  let x := inner ℝ (r - p) u
  let y := ‖(r - p) - x • u‖
  P₂ + x • e₁ + y • e₂

lemma hingeThirdPt_dists {P₂ Q₂ : E2} {p q r : E3}
    (hpq : p ≠ q) (hPQ : dist P₂ Q₂ = dist p q) :
    dist P₂ (hingeThirdPt P₂ Q₂ p q r) = dist p r ∧
    dist Q₂ (hingeThirdPt P₂ Q₂ p q r) = dist q r := by
  set L := ‖q - p‖
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  set e₁ := L⁻¹ • (Q₂ - P₂)
  set e₂ := rot90E2 e₁
  set u := L⁻¹ • (q - p)
  set x := inner ℝ (r - p) u
  set y := ‖(r - p) - x • u‖
  have hQP_norm : ‖Q₂ - P₂‖ = L := by
    rw [← dist_eq_norm, dist_comm, hPQ, dist_comm, dist_eq_norm]
  have he1_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hL)), hQP_norm,
      inv_mul_cancel₀ (ne_of_gt hL)]
  have he2_norm : ‖e₂‖ = 1 := by rw [norm_rot90E2, he1_norm]
  have he12 : inner ℝ e₁ e₂ = 0 := inner_rot90E2 e₁
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hL)),
      inv_mul_cancel₀ (ne_of_gt hL)]
  have horth_u : inner ℝ u ((r - p) - x • u) = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm,
      one_pow, mul_one, real_inner_comm]
    exact sub_self x
  have horth_sq : ∀ a : ℝ, ‖a • e₁ + y • e₂‖ ^ 2 = a ^ 2 + y ^ 2 := by
    intro a
    rw [norm_add_sq_real, norm_smul a e₁, norm_smul y e₂, he1_norm, he2_norm, mul_one, mul_one,
      real_inner_smul_left, real_inner_smul_right, he12, mul_zero, mul_zero, mul_zero,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have horth_u_sq : ∀ a : ℝ, ‖a • u + ((r - p) - x • u)‖ ^ 2 = a ^ 2 + y ^ 2 := by
    intro a
    rw [norm_add_sq_real, norm_smul a u, hu_norm, mul_one, real_inner_smul_left, horth_u,
      mul_zero, mul_zero, Real.norm_eq_abs, sq_abs]
    ring
  constructor
  · have h1 : dist P₂ (hingeThirdPt P₂ Q₂ p q r) = ‖x • e₁ + y • e₂‖ := by
      rw [dist_comm, dist_eq_norm]
      congr 1
      dsimp only [hingeThirdPt, L, e₁, e₂, u, x, y]
      abel
    have h2 : dist p r = ‖x • u + ((r - p) - x • u)‖ := by
      rw [dist_comm, dist_eq_norm]
      congr 1
      abel
    rw [h1, h2]
    have hsq : ‖x • e₁ + y • e₂‖ ^ 2 = ‖x • u + ((r - p) - x • u)‖ ^ 2 := by
      rw [horth_sq x, horth_u_sq x]
    nlinarith [norm_nonneg (x • e₁ + y • e₂), norm_nonneg (x • u + ((r - p) - x • u))]
  · have hQ_eq : Q₂ - P₂ = L • e₁ := by
      dsimp only [e₁]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hL), one_smul]
    have hq_eq : q - p = L • u := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hL), one_smul]
    have h1 : dist Q₂ (hingeThirdPt P₂ Q₂ p q r) = ‖(x - L) • e₁ + y • e₂‖ := by
      rw [dist_comm, dist_eq_norm]
      congr 1
      calc (P₂ + x • e₁ + y • e₂) - Q₂
          = x • e₁ - (Q₂ - P₂) + y • e₂ := by abel
        _ = x • e₁ - L • e₁ + y • e₂ := by rw [hQ_eq]
        _ = (x - L) • e₁ + y • e₂ := by rw [sub_smul]
    have h2 : dist q r = ‖(x - L) • u + ((r - p) - x • u)‖ := by
      rw [dist_comm, dist_eq_norm]
      congr 1
      calc r - q = (r - p) - (q - p) := by abel
        _ = (r - p) - L • u := by rw [hq_eq]
        _ = (x - L) • u + ((r - p) - x • u) := by rw [sub_smul]; abel
    rw [h1, h2]
    have hsq : ‖(x - L) • e₁ + y • e₂‖ ^ 2 = ‖(x - L) • u + ((r - p) - x • u)‖ ^ 2 := by
      rw [horth_sq (x - L), horth_u_sq (x - L)]
    nlinarith [norm_nonneg ((x - L) • e₁ + y • e₂), norm_nonneg ((x - L) • u + ((r - p) - x • u))]

open Classical in
/-- Map a triangle `{p, q, r}` isometrically to `E2` given the planar images `P₂, Q₂` of `p, q`. -/
@[expose] noncomputable def placeTri (P₂ Q₂ : E2) (p q r : E3) (z : E3) : E2 :=
  if z = p then P₂
  else if z = q then Q₂
  else hingeThirdPt P₂ Q₂ p q r

lemma placeTri_isometry {P₂ Q₂ : E2} {p q r : E3}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hPQ : dist P₂ Q₂ = dist p q) :
    ∀ a ∈ ({p, q, r} : Finset E3), ∀ b ∈ ({p, q, r} : Finset E3),
      dist (placeTri P₂ Q₂ p q r a) (placeTri P₂ Q₂ p q r b) = dist a b := by
  have hd := hingeThirdPt_dists (r := r) hpq hPQ
  have hp_val : placeTri P₂ Q₂ p q r p = P₂ := by simp [placeTri]
  have hq_val : placeTri P₂ Q₂ p q r q = Q₂ := by simp [placeTri, hpq.symm]
  have hr_val : placeTri P₂ Q₂ p q r r = hingeThirdPt P₂ Q₂ p q r := by
    simp [placeTri, hpr.symm, hqr.symm]
  intro a ha b hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · simp
  · rw [hp_val, hq_val]; exact hPQ
  · rw [hp_val, hr_val]; exact hd.1
  · rw [hq_val, hp_val, dist_comm, hPQ, dist_comm]
  · simp
  · rw [hq_val, hr_val]; exact hd.2
  · rw [hr_val, hp_val, dist_comm, hd.1, dist_comm]
  · rw [hr_val, hq_val, dist_comm, hd.2, dist_comm]
  · simp

/-- **Generic Connected Development Theorem:**
Any dual-connected finite family `F` of triangles in `E3` admits a connected development `φ`.
Works for both full polyhedra (`faces S`) and convex caps (`capFaces S n c`). -/
theorem exists_connected_development_of_dual_connected
    (F : Finset (Finset E3))
    (hcard : ∀ T ∈ F, T.card = 3)
    (hconn : IsDualConnected F) :
    ∃ φ, IsDevelopment F φ ∧ IsConnected F φ := by
  classical
  by_cases hF : F.Nonempty
  · have hextend : ∀ (k : ℕ) (G : Finset (Finset E3)),
        G ⊆ F → G.Nonempty → (F \ G).card = k →
        (∃ φ, IsDevelopment G φ ∧ IsConnected G φ) →
        ∃ φ, IsDevelopment F φ ∧ IsConnected F φ := by
      intro k
      induction k with
      | zero =>
        intro G hGF _ hrem hdev
        have hGF_eq : G = F := by
          have hs : F \ G = ∅ := Finset.card_eq_zero.mp hrem
          exact Finset.Subset.antisymm hGF (Finset.sdiff_eq_empty_iff_subset.mp hs)
        rwa [← hGF_eq]
      | succ k ih =>
        intro G hGF hGne hrem ⟨φ, hdevG, hconnG⟩
        obtain ⟨T0, hT0⟩ := hGne
        have hdiff_ne : (F \ G).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨T1, hT1⟩ := hdiff_ne
        have hpath := hconn T0 (hGF hT0) T1 (Finset.mem_sdiff.mp hT1).1
        have hstep : ∃ T ∈ G, ∃ T' ∈ F \ G, DualAdj T T' := by
          have hwalk : ∀ {A B : Finset E3},
              Relation.ReflTransGen (fun X Y => X ∈ F ∧ Y ∈ F ∧ DualAdj X Y) A B →
              A ∈ G → B ∈ F \ G → ∃ T ∈ G, ∃ T' ∈ F \ G, DualAdj T T' := by
            intro A B hrel
            induction hrel with
            | refl => intro hA hB; exact absurd hA (Finset.mem_sdiff.mp hB).2
            | @tail X Y _ hlast ih_walk =>
              intro hA hY
              by_cases hX : X ∈ G
              · exact ⟨X, hX, Y, hY, hlast.2.2⟩
              · exact ih_walk hA (Finset.mem_sdiff.mpr ⟨hlast.1, hX⟩)
          exact hwalk hpath hT0 hT1
        obtain ⟨T, hTG, T', hT'diff, p, q, hpq, hpT, hqT, hpT', hqT'⟩ := hstep
        have hT'F : T' ∈ F := (Finset.mem_sdiff.mp hT'diff).1
        have hT'nG : T' ∉ G := (Finset.mem_sdiff.mp hT'diff).2
        have hT'card : T'.card = 3 := hcard T' hT'F
        obtain ⟨r, hrT', hrp, hrq⟩ : ∃ r ∈ T', r ≠ p ∧ r ≠ q := by
          have hsub : ({p, q} : Finset E3) ⊆ T' := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hcard2 : ({p, q} : Finset E3).card = 2 := by
            rw [Finset.card_insert_of_notMem (by simp [hpq]), Finset.card_singleton]
          have hne : (T' \ {p, q}).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hT'card, hcard2]
            omega
          obtain ⟨r, hr⟩ := hne
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          exact ⟨r, hr.1, hr.2.1, hr.2.2⟩
        have hT'_eq : T' = {p, q, r} := by
          have hsub3 : ({p, q, r} : Finset E3) ⊆ T' := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          have hcard3 : ({p, q, r} : Finset E3).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hrq.symm]
            · simp [hpq, hrp.symm]
          exact (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
        let φ' : Finset E3 → E3 → E2 :=
          fun A z => if A = T' then placeTri (φ T p) (φ T q) p q r z else φ A z
        have hdevG' : IsDevelopment (insert T' G) φ' := by
          intro A hA a ha b hb
          rcases Finset.mem_insert.mp hA with rfl | hAG
          · simp only [φ', ↓reduceIte]
            rw [hT'_eq] at ha hb
            exact placeTri_isometry hpq hrp.symm hrq.symm (hdevG T hTG p hpT q hqT) a ha b hb
          · have hne : A ≠ T' := fun h => hT'nG (h ▸ hAG)
            simp only [φ', hne, ↓reduceIte]
            exact hdevG A hAG a ha b hb
        have hhinged_TT' : Hinged φ' T T' := by
          have hne : T ≠ T' := fun h => hT'nG (h ▸ hTG)
          refine ⟨p, q, hpq, hpT, hqT, hpT', hqT', ?_, ?_⟩
          · simp [φ', hne, placeTri]
          · simp [φ', hne, placeTri, hpq.symm]
        have hhinged_T'T : Hinged φ' T' T := by
          obtain ⟨u, v, huv, hu1, hv1, hu2, hv2, hfu, hfv⟩ := hhinged_TT'
          exact ⟨u, v, huv, hu2, hv2, hu1, hv1, hfu.symm, hfv.symm⟩
        have hconnG' : IsConnected (insert T' G) φ' := by
          have hlift : ∀ {A B},
              Relation.ReflTransGen (fun X Y => X ∈ G ∧ Y ∈ G ∧ Hinged φ X Y) A B →
              Relation.ReflTransGen (fun X Y => X ∈ insert T' G ∧ Y ∈ insert T' G ∧ Hinged φ' X Y)
                A B := by
            intro A B hr
            induction hr with
            | refl => exact Relation.ReflTransGen.refl
            | @tail X Y _ hstep ih_r =>
              obtain ⟨hX, hY, u, v, huv, huX, hvX, huY, hvY, hfu, hfv⟩ := hstep
              have hXne : X ≠ T' := fun h => hT'nG (h ▸ hX)
              have hYne : Y ≠ T' := fun h => hT'nG (h ▸ hY)
              exact Relation.ReflTransGen.tail ih_r
                ⟨Finset.mem_insert_of_mem hX, Finset.mem_insert_of_mem hY,
                 u, v, huv, huX, hvX, huY, hvY,
                 by simpa [φ', hXne, hYne] using hfu,
                 by simpa [φ', hXne, hYne] using hfv⟩
          have hstep_TT' : Relation.ReflTransGen
              (fun X Y => X ∈ insert T' G ∧ Y ∈ insert T' G ∧ Hinged φ' X Y) T T' :=
            Relation.ReflTransGen.single
              ⟨Finset.mem_insert_of_mem hTG, Finset.mem_insert_self .., hhinged_TT'⟩
          have hstep_T'T : Relation.ReflTransGen
              (fun X Y => X ∈ insert T' G ∧ Y ∈ insert T' G ∧ Hinged φ' X Y) T' T :=
            Relation.ReflTransGen.single
              ⟨Finset.mem_insert_self .., Finset.mem_insert_of_mem hTG, hhinged_T'T⟩
          intro A hA B hB
          rcases Finset.mem_insert.mp hA with rfl | hAG <;>
            rcases Finset.mem_insert.mp hB with rfl | hBG
          · exact Relation.ReflTransGen.refl
          · exact hstep_T'T.trans (hlift (hconnG T hTG B hBG))
          · exact (hlift (hconnG A hAG T hTG)).trans hstep_TT'
          · exact hlift (hconnG A hAG B hBG)
        have hrem' : (F \ insert T' G).card = k := by
          have heq : F \ insert T' G = (F \ G).erase T' := by
            ext X; simp [and_left_comm]
          rw [heq, Finset.card_erase_of_mem hT'diff, hrem]
          omega
        exact ih (insert T' G) (Finset.insert_subset hT'F hGF) ⟨T', Finset.mem_insert_self ..⟩
          hrem' ⟨φ', hdevG', hconnG'⟩
    obtain ⟨T0, hT0F⟩ := hF
    obtain ⟨p, q, r, hpq, hpr, hqr, hT0_eq⟩ := Finset.card_eq_three.mp (hcard T0 hT0F)
    let P₂ : E2 := 0
    let Q₂ : E2 := WithLp.toLp 2 (fun i : Fin 2 => match i with | ⟨0, _⟩ => dist p q | ⟨1, _⟩ => 0)
    have hPQ : dist P₂ Q₂ = dist p q := by
      rw [dist_comm, dist_eq_norm]
      have hsq : ‖Q₂ - P₂‖ ^ 2 = (dist p q) ^ 2 := by
        simp [P₂, Q₂, norm_sq_E2]
      nlinarith [norm_nonneg (Q₂ - P₂), dist_nonneg (x := p) (y := q)]
    let φ0 : Finset E3 → E3 → E2 := fun _ z => placeTri P₂ Q₂ p q r z
    have hdev0 : IsDevelopment {T0} φ0 := by
      intro A hA a ha b hb
      rw [Finset.mem_singleton.mp hA] at ha hb
      rw [hT0_eq] at ha hb
      exact placeTri_isometry hpq hpr hqr hPQ a ha b hb
    have hconn0 : IsConnected {T0} φ0 := by
      intro A hA B hB
      rw [Finset.mem_singleton.mp hA, Finset.mem_singleton.mp hB]
    exact hextend (F \ {T0}).card {T0} (Finset.singleton_subset_iff.mpr hT0F)
      ⟨T0, Finset.mem_singleton_self _⟩ rfl ⟨φ0, hdev0, hconn0⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF
    exact ⟨fun _ _ => 0, fun _ h => by simp at h, fun _ h => by simp at h⟩

/-! ### Certifying Dual-Tree Checker (O(m log m) for both full polyhedra and caps) -/

/-- Check whether two index triples share at least two distinct vertex indices. -/
@[expose] def sharesEdgeIdx (t1 t2 : ℕ × ℕ × ℕ) : Bool :=
  let mem2 (v : ℕ) := (v == t2.1) || (v == t2.2.1) || (v == t2.2.2)
  let c := (if mem2 t1.1 then 1 else 0) +
           (if mem2 t1.2.1 then 1 else 0) +
           (if mem2 t1.2.2 then 1 else 0)
  decide (2 ≤ c)

lemma dualAdj_of_sharesEdgeIdx (M : IntMesh) (hnd : M.verts.Nodup)
    {t1 t2 : ℕ × ℕ × ℕ}
    (hv1 : t1.1 < M.verts.length ∧ t1.2.1 < M.verts.length ∧ t1.2.2 < M.verts.length ∧
           t1.1 ≠ t1.2.1 ∧ t1.2.1 ≠ t1.2.2 ∧ t1.2.2 ≠ t1.1)
    (hsh : sharesEdgeIdx t1 t2 = true) :
    DualAdj (M.triFinset t1) (M.triFinset t2) := by
  rcases t1 with ⟨a, b, c⟩
  rcases t2 with ⟨a', b', c'⟩
  dsimp only [sharesEdgeIdx, decide_eq_true_eq] at hsh
  have hmem_tri : ∀ x, ((x == a') || (x == b') || (x == c')) = true →
      M.pt x ∈ M.triFinset (a', b', c') := by
    intro x hx
    simp only [Bool.or_eq_true, beq_iff_eq] at hx
    simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton]
    rcases hx with (rfl | rfl) | rfl <;> tauto
  have hne : ∀ {i j}, i < M.verts.length → j < M.verts.length → i ≠ j → M.pt i ≠ M.pt j :=
    fun hi hj hij heq => hij (M.pt_inj_of_nodup hnd hi hj heq)
  by_cases ha : ((a == a') || (a == b') || (a == c')) = true
  · by_cases hb : ((b == a') || (b == b') || (b == c')) = true
    · exact ⟨M.pt a, M.pt b, hne hv1.1 hv1.2.1 hv1.2.2.2.1,
        by simp [IntMesh.triFinset], by simp [IntMesh.triFinset], hmem_tri a ha, hmem_tri b hb⟩
    · by_cases hc : ((c == a') || (c == b') || (c == c')) = true
      · exact ⟨M.pt a, M.pt c, hne hv1.1 hv1.2.2.1 hv1.2.2.2.2.2.symm,
          by simp [IntMesh.triFinset], by simp [IntMesh.triFinset], hmem_tri a ha, hmem_tri c hc⟩
      · simp [ha, hb, hc] at hsh
  · by_cases hb : ((b == a') || (b == b') || (b == c')) = true
    · by_cases hc : ((c == a') || (c == b') || (c == c')) = true
      · exact ⟨M.pt b, M.pt c, hne hv1.2.1 hv1.2.2.1 hv1.2.2.2.2.1,
          by simp [IntMesh.triFinset], by simp [IntMesh.triFinset], hmem_tri b hb, hmem_tri c hc⟩
      · simp [ha, hb, hc] at hsh
    · by_cases hc : ((c == a') || (c == b') || (c == c')) = true <;> simp [ha, hb, hc] at hsh

/-- Helper for `checkDualTree` (exposed for cross-module `decide +kernel`). -/
@[expose] def checkDualTreeGo (m : ℕ) (tTree : BitTree (ℕ × ℕ × ℕ)) (pTree : BitTree (ℕ × ℕ))
    (i : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (par, dep) :: rest =>
    let ok :=
      if i == 0 then dep == 0
      else
        decide (par < m) &&
        decide ((pTree.getD par (0, 0)).2 < dep) &&
        sharesEdgeIdx (tTree.getD i (0, 0, 0)) (tTree.getD par (0, 0, 0))
    ok && checkDualTreeGo m tTree pTree (i + 1) rest

/-- Check a spanning-tree witness `tree : List (ℕ × ℕ)` (storing `(parentIdx, depth)` for each
triangle in `ts`). Runs in `O(m log m)` kernel steps via `BitTree`. -/
@[expose] def checkDualTree (ts : List (ℕ × ℕ × ℕ)) (tree : List (ℕ × ℕ)) : Bool :=
  let m := ts.length
  if m == 0 then true
  else if tree.length != m then false
  else
    checkDualTreeGo m (BitTree.ofList ts) (BitTree.ofList tree) 0 tree

lemma checkDualTreeGo_spec
    (m : ℕ) (tTree : BitTree (ℕ × ℕ × ℕ)) (pTree : BitTree (ℕ × ℕ)) :
    ∀ (l : List (ℕ × ℕ)) (start : ℕ),
      checkDualTreeGo m tTree pTree start l = true →
      ∀ k (hk : k < l.length),
        let (par, dep) := l[k]'hk
        if start + k == 0 then dep = 0
        else par < m ∧ (pTree.getD par (0, 0)).2 < dep ∧
          sharesEdgeIdx (tTree.getD (start + k) (0, 0, 0)) (tTree.getD par (0, 0, 0)) = true
  | [], _, _, k, hk => by simp at hk
  | (par, dep) :: rest, start, h, 0, _ => by
    simp only [checkDualTreeGo, Bool.and_eq_true] at h
    simp only [Nat.add_zero, List.getElem_cons_zero]
    split at h
    · rename_i h0
      simp only [h0, ↓reduceIte]
      exact beq_iff_eq.mp h.1
    · rename_i h0
      simp only [h0, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
  | (_, _) :: rest, start, h, k + 1, hk => by
    simp only [checkDualTreeGo, Bool.and_eq_true] at h
    have ih := checkDualTreeGo_spec m tTree pTree rest (start + 1) h.2 k
      (Nat.lt_of_succ_lt_succ hk)
    simpa [Nat.add_assoc, Nat.add_comm 1 k, List.getElem_cons_succ] using ih

/-- Soundness of `checkDualTree`: proves `IsDualConnected` for any face list `ts` of `M`. -/
theorem IntMesh.isDualConnected_of_checkDualTree (M : IntMesh)
    (ts : List (ℕ × ℕ × ℕ)) (tree : List (ℕ × ℕ))
    (hnd : M.verts.Nodup)
    (hval : ∀ t ∈ ts, t.1 < M.verts.length ∧ t.2.1 < M.verts.length ∧ t.2.2 < M.verts.length ∧
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1)
    (hcheck : checkDualTree ts tree = true) :
    IsDualConnected (ts.map M.triFinset).toFinset := by
  classical
  set F := (ts.map M.triFinset).toFinset
  by_cases hm : ts.length = 0
  · have hts : ts = [] := List.eq_nil_of_length_eq_zero hm
    intro T hT
    simp [F, hts] at hT
  · have hm_pos : 0 < ts.length := Nat.pos_of_ne_zero hm
    unfold checkDualTree at hcheck
    dsimp only at hcheck
    have hm_beq : (ts.length == 0) = false := beq_false_of_ne hm
    rw [hm_beq] at hcheck
    simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
    have hlen : tree.length = ts.length := by
      by_contra hne
      have : (tree.length != ts.length) = true := bne_iff_ne.mpr hne
      simp [this] at hcheck
    have hlen_bne : (tree.length != ts.length) = false := by simp [hlen]
    rw [hlen_bne] at hcheck
    simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
    have hspec := checkDualTreeGo_spec ts.length (BitTree.ofList ts)
      (BitTree.ofList tree) tree 0 hcheck
    have hreach : ∀ (d : ℕ) (i : ℕ) (hi : i < ts.length),
        (tree[i]'(hlen.symm ▸ hi)).2 ≤ d →
        Relation.ReflTransGen (fun A B => A ∈ F ∧ B ∈ F ∧ DualAdj A B)
          (M.triFinset (ts[i]'hi)) (M.triFinset (ts[0]'hm_pos)) ∧
        Relation.ReflTransGen (fun A B => A ∈ F ∧ B ∈ F ∧ DualAdj A B)
          (M.triFinset (ts[0]'hm_pos)) (M.triFinset (ts[i]'hi)) := by
      intro d
      induction d with
      | zero =>
        intro i hi hd
        by_cases hi0 : i = 0
        · subst hi0; exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
        · have hs := hspec i (hlen.symm ▸ hi)
          simp only [Nat.zero_add, beq_false_of_ne hi0, Bool.false_eq_true, ↓reduceIte] at hs
          omega
      | succ d ih =>
        intro i hi hd
        by_cases hi0 : i = 0
        · subst hi0; exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
        · have hs := hspec i (hlen.symm ▸ hi)
          simp only [Nat.zero_add, beq_false_of_ne hi0, Bool.false_eq_true, ↓reduceIte] at hs
          set par := (tree[i]'(hlen.symm ▸ hi)).1
          have hpar_lt : par < ts.length := hs.1
          have hpar_dep : (tree[par]'(hlen.symm ▸ hpar_lt)).2 ≤ d := by
            have hlt := hs.2.1
            rw [BitTree.getD_ofList, list_getD_eq_getElem _ _ (hlen.symm ▸ hpar_lt)] at hlt
            omega
          have hsh : sharesEdgeIdx (ts[i]'hi) (ts[par]'hpar_lt) = true := by
            have h1 := hs.2.2
            rw [BitTree.getD_ofList, BitTree.getD_ofList,
              list_getD_eq_getElem _ _ hi, list_getD_eq_getElem _ _ hpar_lt] at h1
            exact h1
          have hadj : DualAdj (M.triFinset (ts[i]'hi)) (M.triFinset (ts[par]'hpar_lt)) :=
            dualAdj_of_sharesEdgeIdx M hnd (hval _ (List.getElem_mem hi)) hsh
          have hadj_sym : DualAdj (M.triFinset (ts[par]'hpar_lt)) (M.triFinset (ts[i]'hi)) := by
            obtain ⟨p, q, hpq, hp1, hq1, hp2, hq2⟩ := hadj
            exact ⟨p, q, hpq, hp2, hq2, hp1, hq1⟩
          have hiF : M.triFinset (ts[i]'hi) ∈ F :=
            List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hi))
          have hparF : M.triFinset (ts[par]'hpar_lt) ∈ F :=
            List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hpar_lt))
          obtain ⟨h1, h2⟩ := ih par hpar_lt hpar_dep
          exact ⟨Relation.ReflTransGen.head ⟨hiF, hparF, hadj⟩ h1,
                 Relation.ReflTransGen.tail h2 ⟨hparF, hiF, hadj_sym⟩⟩
    intro T hT T' hT'
    rw [List.mem_toFinset, List.mem_map] at hT hT'
    obtain ⟨t1, ht1, rfl⟩ := hT
    obtain ⟨t2, ht2, rfl⟩ := hT'
    obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp ht1
    obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp ht2
    have hr1 := (hreach (tree[i1]'(hlen.symm ▸ hi1)).2 i1 hi1 (Nat.le_refl _)).1
    have hr2 := (hreach (tree[i2]'(hlen.symm ▸ hi2)).2 i2 hi2 (Nat.le_refl _)).2
    exact hr1.trans hr2

/-- One-liner: construct a connected development for any `ts ⊆ M.tris` certified by `checkDualTree`. -/
theorem IntMesh.exists_connected_development_of_dualTree (M : IntMesh)
    (ts : List (ℕ × ℕ × ℕ)) (tree : List (ℕ × ℕ))
    (hnd : M.verts.Nodup)
    (hval : ∀ t ∈ ts, t.1 < M.verts.length ∧ t.2.1 < M.verts.length ∧ t.2.2 < M.verts.length ∧
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1)
    (hcheck : checkDualTree ts tree = true) :
    ∃ φ, IsDevelopment (ts.map M.triFinset).toFinset φ ∧
      IsConnected (ts.map M.triFinset).toFinset φ := by
  classical
  apply exists_connected_development_of_dual_connected
  · intro T hT
    rw [List.mem_toFinset, List.mem_map] at hT
    obtain ⟨⟨a, b, c⟩, ht, rfl⟩ := hT
    obtain ⟨ha, hb, hc, hab, hbc, hca⟩ := hval (a, b, c) ht
    have hne : ∀ {i j}, i < M.verts.length → j < M.verts.length → i ≠ j → M.pt i ≠ M.pt j :=
      fun hi hj hij heq => hij (M.pt_inj_of_nodup hnd hi hj heq)
    unfold IntMesh.triFinset
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne hb hc hbc]
    · simp [hne ha hb hab, hne ha hc hca.symm]
  · exact M.isDualConnected_of_checkDualTree ts tree hnd hval hcheck

/-- Convenience wrapper: connected development for `faces M.vertSet` from `checkStructure`,
face convexity, and `checkDualTree M.tris tree = true`. -/
theorem IntMesh.exists_connected_development_faces_of_checks (M : IntMesh)
    (tree : List (ℕ × ℕ))
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    (hcheck : checkDualTree M.tris tree = true) :
    ∃ φ, IsDevelopment (faces M.vertSet) φ ∧ IsConnected (faces M.vertSet) φ := by
  rw [M.faces_eq_faceFinsets_of_checks hstruct hconv]
  simp only [IntMesh.checkStructure, Bool.and_eq_true, decide_eq_true_eq] at hstruct
  obtain ⟨⟨⟨⟨⟨⟨_, hdist⟩, hval⟩, _⟩, _⟩, _⟩, _⟩ := hstruct
  exact M.exists_connected_development_of_dualTree M.tris tree
    (M.verts_nodup_of_check hdist) (fun t ht => M.trisValid_spec hval ht) hcheck

/-! ## 7. Quantitative Quality Metrics & Convex Cap Theorems -/

/-- Certify `MinVertexDegreeGE M.vertSet d` in `O(m log m)` kernel steps. -/
theorem IntMesh.minVertexDegreeGE_of_check (M : IntMesh) (d : ℕ)
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    (hdeg : checkMinDegree M.verts.length M.tris d = true) :
    MinVertexDegreeGE M.vertSet d := by
  classical
  rw [MinVertexDegreeGE, M.faces_eq_faceFinsets_of_checks hstruct hconv]
  simp only [IntMesh.checkStructure, Bool.and_eq_true, decide_eq_true_eq] at hstruct
  obtain ⟨⟨⟨⟨⟨⟨_, hdist⟩, hval⟩, hq0⟩, hmani⟩, _⟩, _⟩ := hstruct
  have hnd := M.verts_nodup_of_check hdist
  have hnd_f := M.map_triFinset_nodup hnd hval hq0 hmani
  have hdistinct : ∀ t ∈ M.tris, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 :=
    fun t ht => by
      have := M.trisValid_spec hval ht
      exact ⟨this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2⟩
  intro p hp
  have hp_map : p ∈ M.verts.map M.toE3 := List.mem_toFinset.mp hp
  obtain ⟨pv, hpv, rfl⟩ := List.mem_map.mp hp_map
  obtain ⟨v, hv_lt, hv_eq⟩ := List.mem_iff_getElem.mp hpv
  have hpv_eq : M.pt v = M.toE3 pv := by
    unfold IntMesh.pt IntMesh.ptZ
    rw [list_getD_eq_getElem _ _ hv_lt, hv_eq]
  rw [← hpv_eq]
  have hcnt := checkMinDegree_spec M.verts.length M.tris d hdistinct hdeg v hv_lt
  let Fv := M.tris.filter fun t => (v == t.1) || (v == t.2.1) || (v == t.2.2)
  have hFv_nd : (Fv.map M.triFinset).Nodup :=
    hnd_f.sublist ((List.filter_sublist).map M.triFinset)
  have hsub : (Fv.map M.triFinset).toFinset ⊆ M.faceFinsets.filter (fun T => M.pt v ∈ T) := by
    intro T hT
    rw [List.mem_toFinset, List.mem_map] at hT
    obtain ⟨t, ht, rfl⟩ := hT
    have ht_tris : t ∈ M.tris := (List.mem_filter.mp ht).1
    have hv_in : v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
      have hc := (List.mem_filter.mp ht).2
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      tauto
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem ht_tris), ?_⟩
    simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton]
    rcases hv_in with rfl | rfl | rfl <;> tauto
  have hcard_eq : (Fv.map M.triFinset).toFinset.card = Fv.length := by
    rw [List.toFinset_card_of_nodup hFv_nd, List.length_map]
  exact hcnt.trans (hcard_eq ▸ Finset.card_le_card hsub)

/-! ### Exact-Integer Cosine / Angle Bounds -/

/-- Exact integer test for `⟪u, v⟫ / (‖u‖ ‖v‖) > c_num / c_den` (for nonzero `u, v` and `c_den > 0`).
Works for ALL angles (acute, right, and obtuse). -/
@[expose] def cosGtZ (u v : Vec3Z) (c_num : ℤ) (c_den : ℕ) : Bool :=
  let d := dotZ u v
  let nu := normSqZ u
  let nv := normSqZ v
  let cd : ℤ := (c_den : ℤ)
  decide (0 < nu) && decide (0 < nv) &&
  if 0 ≤ c_num then
    decide (0 < d) && decide (c_num * c_num * nu * nv < cd * cd * d * d)
  else
    decide (0 ≤ d) || decide (cd * cd * d * d < c_num * c_num * nu * nv)

/-- Exact integer test for `⟪u, v⟫ / (‖u‖ ‖v‖) ≤ c_num / c_den` (for nonzero `u, v` and `c_den > 0`).
Works for ALL angles (acute, right, and obtuse). -/
@[expose] def cosLeZ (u v : Vec3Z) (c_num : ℤ) (c_den : ℕ) : Bool :=
  let d := dotZ u v
  let nu := normSqZ u
  let nv := normSqZ v
  let cd : ℤ := (c_den : ℤ)
  decide (0 < nu) && decide (0 < nv) &&
  if 0 ≤ c_num then
    decide (d ≤ 0) || decide (cd * cd * d * d ≤ c_num * c_num * nu * nv)
  else
    decide (d < 0) && decide (c_num * c_num * nu * nv ≤ cd * cd * d * d)

lemma cosGtZ_spec {u v : Vec3Z} {c_num : ℤ} {c_den : ℕ} (hden : 0 < c_den)
    (h : cosGtZ u v c_num c_den = true) :
    (c_num : ℝ) / (c_den : ℝ) <
      inner ℝ (toE3Raw u) (toE3Raw v) / (‖toE3Raw u‖ * ‖toE3Raw v‖) := by
  unfold cosGtZ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hnu, hnv⟩, hcond⟩ := h
  have hnuR : (0 : ℝ) < (normSqZ u : ℝ) := by exact_mod_cast hnu
  have hnvR : (0 : ℝ) < (normSqZ v : ℝ) := by exact_mod_cast hnv
  have hu_pos : 0 < ‖toE3Raw u‖ := by
    have hsq := norm_sq_toE3Raw u
    nlinarith [norm_nonneg (toE3Raw u)]
  have hv_pos : 0 < ‖toE3Raw v‖ := by
    have hsq := norm_sq_toE3Raw v
    nlinarith [norm_nonneg (toE3Raw v)]
  have hcd_pos : (0 : ℝ) < (c_den : ℝ) := Nat.cast_pos.mpr hden
  rw [inner_toE3Raw, div_lt_div_iff₀ hcd_pos (mul_pos hu_pos hv_pos)]
  have hprod_sq : (‖toE3Raw u‖ * ‖toE3Raw v‖) ^ 2 = (normSqZ u : ℝ) * (normSqZ v : ℝ) := by
    rw [mul_pow, norm_sq_toE3Raw, norm_sq_toE3Raw]
  split_ifs at hcond with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hd_pos : (0 : ℝ) < (dotZ u v : ℝ) := by exact_mod_cast hcond.1
    have hsq_lt : (c_num : ℝ) ^ 2 * ((normSqZ u : ℝ) * (normSqZ v : ℝ)) <
        ((c_den : ℝ) * (dotZ u v : ℝ)) ^ 2 := by
      have h1 : ((c_num * c_num * normSqZ u * normSqZ v : ℤ) : ℝ) <
          (((c_den : ℤ) * (c_den : ℤ) * dotZ u v * dotZ u v : ℤ) : ℝ) := by
        exact_mod_cast hcond.2
      push_cast at h1
      linarith
    have hcR : (0 : ℝ) ≤ (c_num : ℝ) := by exact_mod_cast hc
    have hLHS_nn : 0 ≤ (c_num : ℝ) * (‖toE3Raw u‖ * ‖toE3Raw v‖) := by positivity
    have hRHS_nn : 0 ≤ (dotZ u v : ℝ) * (c_den : ℝ) := by positivity
    have hsq2 : ((c_num : ℝ) * (‖toE3Raw u‖ * ‖toE3Raw v‖)) ^ 2 <
        ((dotZ u v : ℝ) * (c_den : ℝ)) ^ 2 := by
      rw [mul_pow, hprod_sq]
      linarith
    nlinarith
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
    have hcR : (c_num : ℝ) < 0 := by exact_mod_cast not_le.mp hc
    rcases hcond with hd_nn | hsq_int
    · have hdR : (0 : ℝ) ≤ (dotZ u v : ℝ) := by exact_mod_cast hd_nn
      have hLHS_neg : (c_num : ℝ) * (‖toE3Raw u‖ * ‖toE3Raw v‖) < 0 :=
        mul_neg_of_neg_of_pos hcR (mul_pos hu_pos hv_pos)
      have hRHS_nn : 0 ≤ (dotZ u v : ℝ) * (c_den : ℝ) := by positivity
      linarith
    · have hsq_lt : ((dotZ u v : ℝ) * (c_den : ℝ)) ^ 2 <
          ((c_num : ℝ) * (‖toE3Raw u‖ * ‖toE3Raw v‖)) ^ 2 := by
        have h1 : (((c_den : ℤ) * (c_den : ℤ) * dotZ u v * dotZ u v : ℤ) : ℝ) <
            ((c_num * c_num * normSqZ u * normSqZ v : ℤ) : ℝ) := by
          exact_mod_cast hsq_int
        push_cast at h1
        rw [mul_pow, mul_pow, hprod_sq]
        linarith
      have hLHS_neg : (c_num : ℝ) * (‖toE3Raw u‖ * ‖toE3Raw v‖) < 0 :=
        mul_neg_of_neg_of_pos hcR (mul_pos hu_pos hv_pos)
      nlinarith

lemma cosLeZ_spec {u v : Vec3Z} {c_num : ℤ} {c_den : ℕ} (hden : 0 < c_den)
    (h : cosLeZ u v c_num c_den = true) :
    inner ℝ (toE3Raw u) (toE3Raw v) / (‖toE3Raw u‖ * ‖toE3Raw v‖) ≤
      (c_num : ℝ) / (c_den : ℝ) := by
  unfold cosLeZ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hnu, hnv⟩, hcond⟩ := h
  have hnuR : (0 : ℝ) < (normSqZ u : ℝ) := by exact_mod_cast hnu
  have hnvR : (0 : ℝ) < (normSqZ v : ℝ) := by exact_mod_cast hnv
  have hu_pos : 0 < ‖toE3Raw u‖ := by
    have hsq := norm_sq_toE3Raw u
    nlinarith [norm_nonneg (toE3Raw u)]
  have hv_pos : 0 < ‖toE3Raw v‖ := by
    have hsq := norm_sq_toE3Raw v
    nlinarith [norm_nonneg (toE3Raw v)]
  have hcd_pos : (0 : ℝ) < (c_den : ℝ) := Nat.cast_pos.mpr hden
  rw [inner_toE3Raw, div_le_div_iff₀ (mul_pos hu_pos hv_pos) hcd_pos]
  have hprod_sq : (‖toE3Raw u‖ * ‖toE3Raw v‖) ^ 2 = (normSqZ u : ℝ) * (normSqZ v : ℝ) := by
    rw [mul_pow, norm_sq_toE3Raw, norm_sq_toE3Raw]
  split_ifs at hcond with hc
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
    have hcR : (0 : ℝ) ≤ (c_num : ℝ) := by exact_mod_cast hc
    have hRHS_nn : 0 ≤ (c_num : ℝ) * (‖toE3Raw u‖ * ‖toE3Raw v‖) := by positivity
    rcases hcond with hd_le | hsq_int
    · have hdR : (dotZ u v : ℝ) ≤ 0 := by exact_mod_cast hd_le
      nlinarith
    · have hsq_le : ((dotZ u v : ℝ) * (c_den : ℝ)) ^ 2 ≤
          ((c_num : ℝ) * (‖toE3Raw u‖ * ‖toE3Raw v‖)) ^ 2 := by
        have h1 : (((c_den : ℤ) * (c_den : ℤ) * dotZ u v * dotZ u v : ℤ) : ℝ) ≤
            ((c_num * c_num * normSqZ u * normSqZ v : ℤ) : ℝ) := by
          exact_mod_cast hsq_int
        push_cast at h1
        rw [mul_pow, mul_pow, hprod_sq]
        linarith
      nlinarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hcR : (c_num : ℝ) < 0 := by exact_mod_cast not_le.mp hc
    have hdR : (dotZ u v : ℝ) < 0 := by exact_mod_cast hcond.1
    have hsq_le : ((c_num : ℝ) * (‖toE3Raw u‖ * ‖toE3Raw v‖)) ^ 2 ≤
        ((dotZ u v : ℝ) * (c_den : ℝ)) ^ 2 := by
      have h1 : ((c_num * c_num * normSqZ u * normSqZ v : ℤ) : ℝ) ≤
          (((c_den : ℤ) * (c_den : ℤ) * dotZ u v * dotZ u v : ℤ) : ℝ) := by
        exact_mod_cast hcond.2
      push_cast at h1
      rw [mul_pow, hprod_sq]
      linarith
    have hLHS_neg : (dotZ u v : ℝ) * (c_den : ℝ) < 0 := mul_neg_of_neg_of_pos hdR hcd_pos
    have hRHS_neg : (c_num : ℝ) * (‖toE3Raw u‖ * ‖toE3Raw v‖) < 0 :=
      mul_neg_of_neg_of_pos hcR (mul_pos hu_pos hv_pos)
    nlinarith

lemma angle_smul_pos {s : ℝ} (hs : 0 < s) (u v : E3) :
    InnerProductGeometry.angle (s • u) (s • v) = InnerProductGeometry.angle u v := by
  unfold InnerProductGeometry.angle
  rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    Real.norm_of_nonneg (le_of_lt hs)]
  congr 1
  have hsne : s ≠ 0 := ne_of_gt hs
  field_simp

/-- Check that all 3 corner angles of every triangle in `ts` have cosine `> c_num / c_den`. -/
@[expose] def checkMaxFaceAngle (verts : List Vec3Z) (ts : List (ℕ × ℕ × ℕ))
    (c_num : ℤ) (c_den : ℕ) : Bool :=
  let tree := BitTree.ofList verts
  ts.all fun (a, b, c) =>
    let pa := tree.getD a (0, 0, 0)
    let pb := tree.getD b (0, 0, 0)
    let pc := tree.getD c (0, 0, 0)
    cosGtZ (subZ pb pa) (subZ pc pa) c_num c_den &&
    cosGtZ (subZ pa pb) (subZ pc pb) c_num c_den &&
    cosGtZ (subZ pa pc) (subZ pb pc) c_num c_den

/-- Check that all 3 corner angles of every triangle in `ts` have cosine `≤ c_num / c_den`. -/
@[expose] def checkMinFaceAngle (verts : List Vec3Z) (ts : List (ℕ × ℕ × ℕ))
    (c_num : ℤ) (c_den : ℕ) : Bool :=
  let tree := BitTree.ofList verts
  ts.all fun (a, b, c) =>
    let pa := tree.getD a (0, 0, 0)
    let pb := tree.getD b (0, 0, 0)
    let pc := tree.getD c (0, 0, 0)
    cosLeZ (subZ pb pa) (subZ pc pa) c_num c_den &&
    cosLeZ (subZ pa pb) (subZ pc pb) c_num c_den &&
    cosLeZ (subZ pa pc) (subZ pb pc) c_num c_den

/-- Certify `MaxFaceAngleLT` for any face list `ts` of `M` given `Real.cos θ ≤ c_num / c_den`
and `0 ≤ θ ≤ π`. -/
theorem IntMesh.maxFaceAngleLT_of_cos_gt (M : IntMesh) (ts : List (ℕ × ℕ × ℕ))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    {c_num : ℤ} {c_den : ℕ} (hden : 0 < c_den)
    (hcos : Real.cos θ ≤ (c_num : ℝ) / (c_den : ℝ))
    (hcheck : checkMaxFaceAngle M.verts ts c_num c_den = true) :
    MaxFaceAngleLT (ts.map M.triFinset).toFinset θ := by
  classical
  intro T hT p hp q hq r hr hpq hpr hqr
  rw [List.mem_toFinset, List.mem_map] at hT
  obtain ⟨⟨a, b, c⟩, ht, rfl⟩ := hT
  simp only [checkMaxFaceAngle, List.all_eq_true, Bool.and_eq_true] at hcheck
  have h1 := hcheck (a, b, c) ht
  simp only [BitTree.getD_ofList] at h1
  have hang : ∀ (uZ vZ : Vec3Z), cosGtZ uZ vZ c_num c_den = true →
      InnerProductGeometry.angle ((M.scale : ℝ)⁻¹ • toE3Raw uZ) ((M.scale : ℝ)⁻¹ • toE3Raw vZ) < θ := by
    intro uZ vZ hgt
    have hgtR := lt_of_le_of_lt hcos (cosGtZ_spec hden hgt)
    rw [angle_smul_pos (inv_pos.mpr M.scale_pos_real)]
    unfold InnerProductGeometry.angle
    rw [← Real.arccos_cos hθ0 hθpi]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos θ) hgtR
      (div_le_one_of_le₀ (real_inner_le_norm _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hdiff : ∀ i j : ℕ, M.pt i - M.pt j = (M.scale : ℝ)⁻¹ • toE3Raw (subZ (M.ptZ i) (M.ptZ j)) := by
    intro i j
    unfold IntMesh.pt IntMesh.toE3
    rw [← smul_sub, ← toE3Raw_sub]
  simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp hq hr
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hpq
    | exact absurd rfl hpr
    | exact absurd rfl hqr
    | (rw [hdiff, hdiff]; exact hang _ _ h1.1.1)
    | (rw [InnerProductGeometry.angle_comm, hdiff, hdiff]; exact hang _ _ h1.1.1)
    | (rw [hdiff, hdiff]; exact hang _ _ h1.1.2)
    | (rw [InnerProductGeometry.angle_comm, hdiff, hdiff]; exact hang _ _ h1.1.2)
    | (rw [hdiff, hdiff]; exact hang _ _ h1.2)
    | (rw [InnerProductGeometry.angle_comm, hdiff, hdiff]; exact hang _ _ h1.2)

/-- Certify `MinFaceAngleGE` for any face list `ts` of `M` given `c_num / c_den ≤ Real.cos θ`
and `0 ≤ θ ≤ π`. -/
theorem IntMesh.minFaceAngleGE_of_cos_le (M : IntMesh) (ts : List (ℕ × ℕ × ℕ))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    {c_num : ℤ} {c_den : ℕ} (hden : 0 < c_den)
    (hcos : (c_num : ℝ) / (c_den : ℝ) ≤ Real.cos θ)
    (hcheck : checkMinFaceAngle M.verts ts c_num c_den = true) :
    MinFaceAngleGE (ts.map M.triFinset).toFinset θ := by
  classical
  intro T hT p hp q hq r hr hpq hpr hqr
  rw [List.mem_toFinset, List.mem_map] at hT
  obtain ⟨⟨a, b, c⟩, ht, rfl⟩ := hT
  simp only [checkMinFaceAngle, List.all_eq_true, Bool.and_eq_true] at hcheck
  have h1 := hcheck (a, b, c) ht
  simp only [BitTree.getD_ofList] at h1
  have hang : ∀ (uZ vZ : Vec3Z), cosLeZ uZ vZ c_num c_den = true →
      θ ≤ InnerProductGeometry.angle ((M.scale : ℝ)⁻¹ • toE3Raw uZ) ((M.scale : ℝ)⁻¹ • toE3Raw vZ) := by
    intro uZ vZ hle
    have hleR := le_trans (cosLeZ_spec hden hle) hcos
    rw [angle_smul_pos (inv_pos.mpr M.scale_pos_real)]
    unfold InnerProductGeometry.angle
    rw [← Real.arccos_cos hθ0 hθpi]
    exact Real.arccos_le_arccos hleR
  have hdiff : ∀ i j : ℕ, M.pt i - M.pt j = (M.scale : ℝ)⁻¹ • toE3Raw (subZ (M.ptZ i) (M.ptZ j)) := by
    intro i j
    unfold IntMesh.pt IntMesh.toE3
    rw [← smul_sub, ← toE3Raw_sub]
  simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp hq hr
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hpq
    | exact absurd rfl hpr
    | exact absurd rfl hqr
    | (rw [hdiff, hdiff]; exact hang _ _ h1.1.1)
    | (rw [InnerProductGeometry.angle_comm, hdiff, hdiff]; exact hang _ _ h1.1.1)
    | (rw [hdiff, hdiff]; exact hang _ _ h1.1.2)
    | (rw [InnerProductGeometry.angle_comm, hdiff, hdiff]; exact hang _ _ h1.1.2)
    | (rw [hdiff, hdiff]; exact hang _ _ h1.2)
    | (rw [InnerProductGeometry.angle_comm, hdiff, hdiff]; exact hang _ _ h1.2)

/-- Convenience wrapper: `MaxFaceAngleLT (faces M.vertSet) θ`. -/
theorem IntMesh.maxFaceAngleLT_faces_of_cos_gt (M : IntMesh)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    {c_num : ℤ} {c_den : ℕ} (hden : 0 < c_den)
    (hcos : Real.cos θ ≤ (c_num : ℝ) / (c_den : ℝ))
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    (hcheck : checkMaxFaceAngle M.verts M.tris c_num c_den = true) :
    MaxFaceAngleLT (faces M.vertSet) θ := by
  rw [M.faces_eq_faceFinsets_of_checks hstruct hconv]
  exact M.maxFaceAngleLT_of_cos_gt M.tris hθ0 hθpi hden hcos hcheck

/-- Convenience wrapper: `MinFaceAngleGE (faces M.vertSet) θ`. -/
theorem IntMesh.minFaceAngleGE_faces_of_cos_le (M : IntMesh)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    {c_num : ℤ} {c_den : ℕ} (hden : 0 < c_den)
    (hcos : (c_num : ℝ) / (c_den : ℝ) ≤ Real.cos θ)
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    (hcheck : checkMinFaceAngle M.verts M.tris c_num c_den = true) :
    MinFaceAngleGE (faces M.vertSet) θ := by
  rw [M.faces_eq_faceFinsets_of_checks hstruct hconv]
  exact M.minFaceAngleGE_of_cos_le M.tris hθ0 hθpi hden hcos hcheck

/-! ### Exact-Integer Edge-Ratio (Spread) Checker -/

/-- Check that every distinct vertex pair has `dMinSq ≤ distSqZ p q` and every pair has
`distSqZ p q ≤ dMaxSq`, and `ρ_num^2 * dMaxSq ≤ ρ_den^2 * dMinSq`. -/
@[expose] def checkEdgeRatio (verts : List Vec3Z) (dMinSq dMaxSq : ℤ)
    (ρ_num : ℤ) (ρ_den : ℕ) : Bool :=
  decide (0 ≤ dMinSq) &&
  decide (0 ≤ dMaxSq) &&
  decide (ρ_num * ρ_num * dMaxSq ≤ (ρ_den : ℤ) * (ρ_den : ℤ) * dMinSq) &&
  verts.all (fun p => verts.all (fun q =>
    decide (distSqZ p q ≤ dMaxSq) && ((p == q) || decide (dMinSq ≤ distSqZ p q))))

/-- Certify `MinEdgeRatioGE M.vertSet ρ` for any `ρ ≤ ρ_num / ρ_den` (`0 ≤ ρ_num`, `0 < ρ_den`). -/
theorem IntMesh.minEdgeRatioGE_of_check (M : IntMesh)
    {ρ : ℝ} {dMinSq dMaxSq ρ_num : ℤ} {ρ_den : ℕ}
    (hden : 0 < ρ_den) (hρ : ρ ≤ (ρ_num : ℝ) / (ρ_den : ℝ)) (hρ_num : 0 ≤ ρ_num)
    (hcheck : checkEdgeRatio M.verts dMinSq dMaxSq ρ_num ρ_den = true) :
    MinEdgeRatioGE M.vertSet ρ := by
  intro p hp q hq hpq a ha b hb
  unfold IntMesh.vertSet at hp hq ha hb
  rw [List.mem_toFinset, List.mem_map] at hp hq ha hb
  obtain ⟨pv, hpv, rfl⟩ := hp
  obtain ⟨qv, hqv, rfl⟩ := hq
  obtain ⟨av, hav, rfl⟩ := ha
  obtain ⟨bv, hbv, rfl⟩ := hb
  have hpv_ne : pv ≠ qv := fun h => hpq (by rw [h])
  simp only [checkEdgeRatio, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hcheck
  obtain ⟨⟨⟨hdmin_nn, hdmax_nn⟩, hratio_int⟩, hpairs⟩ := hcheck
  have hab_le : distSqZ av bv ≤ dMaxSq := (hpairs av hav bv hbv).1
  have hpq_ge : dMinSq ≤ distSqZ pv qv := by
    rcases (hpairs pv hpv qv hqv).2 with heq | hge
    · exact absurd heq hpv_ne
    · exact hge
  have hdist_sq : ∀ u v : Vec3Z,
      (dist (M.toE3 u) (M.toE3 v)) ^ 2 = ((M.scale : ℝ)⁻¹) ^ 2 * (distSqZ u v : ℝ) := by
    intro u v
    rw [dist_eq_norm]
    unfold IntMesh.toE3
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt M.scale_pos_real)),
      mul_pow, ← toE3Raw_sub, norm_sq_toE3Raw, distSqZ]
  have hden_pos : (0 : ℝ) < (ρ_den : ℝ) := Nat.cast_pos.mpr hden
  have hρ_num_nn : (0 : ℝ) ≤ (ρ_num : ℝ) := by exact_mod_cast hρ_num
  have hstep : ((ρ_num : ℝ) / (ρ_den : ℝ)) * dist (M.toE3 av) (M.toE3 bv) ≤
      dist (M.toE3 pv) (M.toE3 qv) := by
    have hsq_le : (((ρ_num : ℝ) / (ρ_den : ℝ)) * dist (M.toE3 av) (M.toE3 bv)) ^ 2 ≤
        (dist (M.toE3 pv) (M.toE3 qv)) ^ 2 := by
      rw [mul_pow, div_pow, hdist_sq av bv, hdist_sq pv qv]
      have hratioR : (ρ_num : ℝ) ^ 2 * (dMaxSq : ℝ) ≤ (ρ_den : ℝ) ^ 2 * (dMinSq : ℝ) := by
        have h1 : ((ρ_num * ρ_num * dMaxSq : ℤ) : ℝ) ≤
            (((ρ_den : ℤ) * (ρ_den : ℤ) * dMinSq : ℤ) : ℝ) := by
          exact_mod_cast hratio_int
        push_cast at h1
        linarith
      have habR : (distSqZ av bv : ℝ) ≤ (dMaxSq : ℝ) := by exact_mod_cast hab_le
      have hpqR : (dMinSq : ℝ) ≤ (distSqZ pv qv : ℝ) := by exact_mod_cast hpq_ge
      have hscale_nn : 0 ≤ ((M.scale : ℝ)⁻¹) ^ 2 := by positivity
      have h1 : (ρ_num : ℝ) ^ 2 * (distSqZ av bv : ℝ) ≤ (ρ_den : ℝ) ^ 2 * (distSqZ pv qv : ℝ) := by
        nlinarith
      have h2 : (ρ_num : ℝ) ^ 2 / (ρ_den : ℝ) ^ 2 * (distSqZ av bv : ℝ) ≤ (distSqZ pv qv : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hden_pos 2)]
        linarith
      nlinarith
    have hLHS_nn : 0 ≤ (ρ_num : ℝ) / (ρ_den : ℝ) * dist (M.toE3 av) (M.toE3 bv) :=
      mul_nonneg (div_nonneg hρ_num_nn (le_of_lt hden_pos)) dist_nonneg
    nlinarith [dist_nonneg (x := M.toE3 pv) (y := M.toE3 qv)]
  exact (mul_le_mul_of_nonneg_right hρ dist_nonneg).trans hstep

/-! ### Convex Cap (`IsCap`, `capFaces`, `TiltLT`) -/

/-- General geometric characterization of `IsCap S n c` for any triangulated polytope `S`:
if no face straddles the plane `⟪n, x⟫ = c` strictly, and every boundary vertex/edge on
`⟪n, x⟫ = c` of a non-cap face is contained in some cap face, then `IsCap S n c` holds. -/
theorem isCap_of_plane_conditions (S : Finset E3) (n : E3) (c : ℝ)
    (hpoly : IsTriangulatedPolytope S)
    (hnostraddle : ∀ T ∈ faces S, (∀ p ∈ T, c ≤ inner ℝ n p) ∨ (∀ p ∈ T, inner ℝ n p ≤ c))
    (hbdy : ∀ T ∈ faces S, ∀ p ∈ T, ∀ q ∈ T,
      inner ℝ n p = c → inner ℝ n q = c →
      ∃ T' ∈ capFaces S n c, p ∈ T' ∧ q ∈ T') :
    IsCap S n c := by
  classical
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hx_front, hxc⟩
    obtain ⟨T, hT_face, hxT⟩ := hpoly.2.2 x hx_front
    have hT_mem : T ∈ faces S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT_face.1, hT_face⟩
    rcases hnostraddle T hT_mem with hcap | hnoncap
    · exact ⟨T, Finset.mem_filter.mpr ⟨hT_mem, hcap⟩, hxT⟩
    · obtain ⟨p1, p2, p3, hp12, hp13, hp23, rfl⟩ := Finset.card_eq_three.mp hT_face.2.1
      rw [Finset.convexHull_eq] at hxT
      obtain ⟨w, hw0, hw1, rfl⟩ := hxT
      rw [Finset.centerMass_eq_of_sum_1 _ id hw1] at hxc ⊢
      simp only [id_eq] at hxc ⊢
      have hdiff_le : ∑ p ∈ ({p1, p2, p3} : Finset E3), w p * (c - inner ℝ n p) ≤ 0 := by
        have h1 : ∑ p ∈ ({p1, p2, p3} : Finset E3), w p * c = c := by
          rw [← Finset.sum_mul, hw1, one_mul]
        have h2 : ∑ p ∈ ({p1, p2, p3} : Finset E3), w p * inner ℝ n p =
            inner ℝ n (∑ p ∈ ({p1, p2, p3} : Finset E3), w p • p) := by
          rw [inner_sum]
          congr 1; ext p; rw [real_inner_smul_right]
        have hsub : ∑ p ∈ ({p1, p2, p3} : Finset E3), w p * (c - inner ℝ n p) =
            (∑ p ∈ ({p1, p2, p3} : Finset E3), w p * c) -
            (∑ p ∈ ({p1, p2, p3} : Finset E3), w p * inner ℝ n p) := by
          rw [← Finset.sum_sub_distrib]; congr 1; ext p; ring
        linarith
      have hterm_nn : ∀ p ∈ ({p1, p2, p3} : Finset E3), 0 ≤ w p * (c - inner ℝ n p) :=
        fun p hp => mul_nonneg (hw0 p hp) (sub_nonneg.mpr (hnoncap p hp))
      have hsum_zero : ∑ p ∈ ({p1, p2, p3} : Finset E3), w p * (c - inner ℝ n p) = 0 :=
        le_antisymm hdiff_le (Finset.sum_nonneg hterm_nn)
      have hpos_eq : ∀ p ∈ ({p1, p2, p3} : Finset E3), w p ≠ 0 → inner ℝ n p = c := by
        intro p hp hwp
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero p hp
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h hwp
        · linarith
      by_cases h1 : w p1 = 0
      · by_cases h2 : w p2 = 0
        · have h3_eq1 : w p3 = 1 := by
            rw [Finset.sum_insert (by simp [hp12, hp13]),
              Finset.sum_insert (by simp [hp23]), Finset.sum_singleton, h1, h2] at hw1
            linarith
          have hp3_eq : inner ℝ n p3 = c := hpos_eq p3 (by simp) (by linarith)
          obtain ⟨T', hT', hp3', _⟩ := hbdy _ hT_mem p3 (by simp) p3 (by simp) hp3_eq hp3_eq
          refine ⟨T', hT', ?_⟩
          rw [Finset.sum_insert (by simp [hp12, hp13]),
            Finset.sum_insert (by simp [hp23]), Finset.sum_singleton, h1, h2, h3_eq1,
            zero_smul, zero_smul, one_smul, zero_add, zero_add]
          exact subset_convexHull ℝ (T' : Set E3) hp3'
        · by_cases h3 : w p3 = 0
          · have h2_eq1 : w p2 = 1 := by
              rw [Finset.sum_insert (by simp [hp12, hp13]),
                Finset.sum_insert (by simp [hp23]), Finset.sum_singleton, h1, h3] at hw1
              linarith
            have hp2_eq : inner ℝ n p2 = c := hpos_eq p2 (by simp) h2
            obtain ⟨T', hT', hp2', _⟩ := hbdy _ hT_mem p2 (by simp) p2 (by simp) hp2_eq hp2_eq
            refine ⟨T', hT', ?_⟩
            rw [Finset.sum_insert (by simp [hp12, hp13]),
              Finset.sum_insert (by simp [hp23]), Finset.sum_singleton, h1, h3, h2_eq1,
              zero_smul, zero_smul, one_smul, zero_add, add_zero]
            exact subset_convexHull ℝ (T' : Set E3) hp2'
          · have hp2_eq : inner ℝ n p2 = c := hpos_eq p2 (by simp) h2
            have hp3_eq : inner ℝ n p3 = c := hpos_eq p3 (by simp) h3
            obtain ⟨T', hT', hp2', hp3'⟩ := hbdy _ hT_mem p2 (by simp) p3 (by simp) hp2_eq hp3_eq
            refine ⟨T', hT', ?_⟩
            rw [Finset.sum_insert (by simp [hp12, hp13]),
              Finset.sum_insert (by simp [hp23]), Finset.sum_singleton, h1, zero_smul, zero_add]
            rw [Finset.sum_insert (by simp [hp12, hp13]),
              Finset.sum_insert (by simp [hp23]), Finset.sum_singleton, h1, zero_add] at hw1
            exact convex_convexHull ℝ (T' : Set E3)
              (subset_convexHull ℝ _ hp2') (subset_convexHull ℝ _ hp3')
              (hw0 p2 (by simp)) (hw0 p3 (by simp)) hw1
      · by_cases h2 : w p2 = 0
        · by_cases h3 : w p3 = 0
          · have h1_eq1 : w p1 = 1 := by
              rw [Finset.sum_insert (by simp [hp12, hp13]),
                Finset.sum_insert (by simp [hp23]), Finset.sum_singleton, h2, h3] at hw1
              linarith
            have hp1_eq : inner ℝ n p1 = c := hpos_eq p1 (by simp) h1
            obtain ⟨T', hT', hp1', _⟩ := hbdy _ hT_mem p1 (by simp) p1 (by simp) hp1_eq hp1_eq
            refine ⟨T', hT', ?_⟩
            rw [Finset.sum_insert (by simp [hp12, hp13]),
              Finset.sum_insert (by simp [hp23]), Finset.sum_singleton, h2, h3, h1_eq1,
              zero_smul, zero_smul, one_smul, add_zero, add_zero]
            exact subset_convexHull ℝ (T' : Set E3) hp1'
          · have hp1_eq : inner ℝ n p1 = c := hpos_eq p1 (by simp) h1
            have hp3_eq : inner ℝ n p3 = c := hpos_eq p3 (by simp) h3
            obtain ⟨T', hT', hp1', hp3'⟩ := hbdy _ hT_mem p1 (by simp) p3 (by simp) hp1_eq hp3_eq
            refine ⟨T', hT', ?_⟩
            rw [Finset.sum_insert (by simp [hp12, hp13]),
              Finset.sum_insert (by simp [hp23]), Finset.sum_singleton, h2, zero_smul, zero_add]
            rw [Finset.sum_insert (by simp [hp12, hp13]),
              Finset.sum_insert (by simp [hp23]), Finset.sum_singleton, h2, zero_add] at hw1
            exact convex_convexHull ℝ (T' : Set E3)
              (subset_convexHull ℝ _ hp1') (subset_convexHull ℝ _ hp3')
              (hw0 p1 (by simp)) (hw0 p3 (by simp)) hw1
        · by_cases h3 : w p3 = 0
          · have hp1_eq : inner ℝ n p1 = c := hpos_eq p1 (by simp) h1
            have hp2_eq : inner ℝ n p2 = c := hpos_eq p2 (by simp) h2
            obtain ⟨T', hT', hp1', hp2'⟩ := hbdy _ hT_mem p1 (by simp) p2 (by simp) hp1_eq hp2_eq
            refine ⟨T', hT', ?_⟩
            rw [Finset.sum_insert (by simp [hp12, hp13]),
              Finset.sum_insert (by simp [hp23]), Finset.sum_singleton, h3, zero_smul, add_zero]
            rw [Finset.sum_insert (by simp [hp12, hp13]),
              Finset.sum_insert (by simp [hp23]), Finset.sum_singleton, h3, add_zero] at hw1
            exact convex_convexHull ℝ (T' : Set E3)
              (subset_convexHull ℝ _ hp1') (subset_convexHull ℝ _ hp2')
              (hw0 p1 (by simp)) (hw0 p2 (by simp)) hw1
          · have hcap : ∀ p ∈ ({p1, p2, p3} : Finset E3), c ≤ inner ℝ n p := by
              intro p hp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with hp_eq | hp_eq | hp_eq
              · rw [hp_eq]; exact le_of_eq (hpos_eq p1 (by simp) h1).symm
              · rw [hp_eq]; exact le_of_eq (hpos_eq p2 (by simp) h2).symm
              · rw [hp_eq]; exact le_of_eq (hpos_eq p3 (by simp) h3).symm
            refine ⟨{p1, p2, p3}, Finset.mem_filter.mpr ⟨hT_mem, hcap⟩, ?_⟩
            rw [Finset.convexHull_eq]
            exact ⟨w, hw0, hw1, by rw [Finset.centerMass_eq_of_sum_1 _ id hw1]; rfl⟩
  · rintro ⟨T, hT_cap, hxT⟩
    have hT_mem : T ∈ faces S := (Finset.mem_filter.mp hT_cap).1
    have hT_ge : ∀ p ∈ T, c ≤ inner ℝ n p := (Finset.mem_filter.mp hT_cap).2
    have hT_face : IsFace S T := (Finset.mem_filter.mp hT_mem).2
    obtain ⟨hT_sub, hT_card, m, b, hT_eq, hT_lt⟩ := hT_face
    constructor
    · have hx_conv : x ∈ convexHull ℝ (S : Set E3) :=
        convexHull_mono (Finset.coe_subset.mpr hT_sub) hxT
      have hconv_le : ∀ z ∈ convexHull ℝ (S : Set E3), inner ℝ m z ≤ b := by
        have hsub : convexHull ℝ (S : Set E3) ⊆ {z : E3 | inner ℝ m z ≤ b} := by
          apply convexHull_min
          · intro p hp
            by_cases hpT : p ∈ T
            · exact le_of_eq (hT_eq p hpT)
            · exact le_of_lt (hT_lt p hp hpT)
          · intro u hu v hv a' b' ha' hb' hab'
            simp only [Set.mem_ofPred_eq] at hu hv ⊢
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
            exact convex_comb_le ha' hb' hab' hu hv
        exact fun z hz => hsub hz
      have hx_eq : inner ℝ m x = b := by
        have hsub : convexHull ℝ (T : Set E3) ⊆ {z : E3 | inner ℝ m z = b} := by
          apply convexHull_min
          · intro p hp; exact hT_eq p hp
          · intro u hu v hv a' b' _ _ hab'
            simp only [Set.mem_ofPred_eq] at hu hv ⊢
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hu, hv, ← add_mul,
              hab', one_mul]
        exact hsub hxT
      have hm_ne : m ≠ 0 := by
        intro hm0
        obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        have hb0 : b = 0 := by
          have := hT_eq p0 hp0
          rw [hm0, inner_zero_left] at this
          exact this.symm
        have hS_sub_T : S ⊆ T := by
          intro q hq
          by_contra hqnot
          have hlt := hT_lt q hq hqnot
          rw [hm0, inner_zero_left, hb0] at hlt
          exact lt_irrefl 0 hlt
        obtain ⟨q1, q2, q3, _, _, _, rfl⟩ := Finset.card_eq_three.mp hT_card
        set nu := crossR (q2 - q1) (q3 - q1)
        obtain ⟨z0, hz0⟩ := hpoly.2.1
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z0 hz0
        have hex_orth : ∃ v : E3, v ≠ 0 ∧ inner ℝ v (q2 - q1) = 0 ∧ inner ℝ v (q3 - q1) = 0 := by
          set u := q2 - q1
          set w := q3 - q1
          have hnonzero_orth1 : ∀ a : E3, ∃ v : E3, v ≠ 0 ∧ inner ℝ v a = 0 := by
            intro a
            let e1 : E3 := EuclideanSpace.single 0 1
            let e2 : E3 := EuclideanSpace.single 1 1
            by_cases h1 : crossR a e1 ≠ 0
            · exact ⟨crossR a e1, h1, inner_crossR_left a e1⟩
            · by_cases h2 : crossR a e2 ≠ 0
              · exact ⟨crossR a e2, h2, inner_crossR_left a e2⟩
              · push Not at h1 h2
                have ha0 : a 0 = 0 := by
                  have := congrArg (fun z : E3 => z 2) h2
                  simp [crossR, e2] at this; exact this
                have ha1 : a 1 = 0 := by
                  have := congrArg (fun z : E3 => z 2) h1
                  simp [crossR, e1] at this; linarith
                have ha2 : a 2 = 0 := by
                  have := congrArg (fun z : E3 => z 1) h1
                  simp [crossR, e1] at this; exact this
                have ha_eq : a = 0 := E3_ext_iff.mpr ⟨ha0, ha1, ha2⟩
                refine ⟨e1, ?_, by rw [ha_eq, inner_zero_right]⟩
                intro h
                have : e1 0 = 0 := by rw [h]; rfl
                simp [e1] at this
          by_cases hnu : crossR u w ≠ 0
          · exact ⟨crossR u w, hnu, inner_crossR_left u w, inner_crossR_right u w⟩
          · push Not at hnu
            by_cases hu0 : u = 0
            · obtain ⟨v, hv, hvw⟩ := hnonzero_orth1 w
              exact ⟨v, hv, by rw [hu0, inner_zero_right], hvw⟩
            · have hdep : ∃ t : ℝ, w = t • u := by
                have hc0 : u 1 * w 2 - u 2 * w 1 = 0 := congrArg (fun z : E3 => z 0) hnu
                have hc1 : u 2 * w 0 - u 0 * w 2 = 0 := congrArg (fun z : E3 => z 1) hnu
                have hc2 : u 0 * w 1 - u 1 * w 0 = 0 := congrArg (fun z : E3 => z 2) hnu
                by_cases h0 : u 0 ≠ 0
                · refine ⟨w 0 / u 0, E3_ext_iff.mpr ⟨?_, ?_, ?_⟩⟩ <;>
                    simp only [PiLp.smul_apply, smul_eq_mul]
                  · field_simp
                  · rw [div_mul_eq_mul_div, eq_div_iff h0]; linarith
                  · rw [div_mul_eq_mul_div, eq_div_iff h0]; linarith
                · push Not at h0
                  by_cases h1 : u 1 ≠ 0
                  · refine ⟨w 1 / u 1, E3_ext_iff.mpr ⟨?_, ?_, ?_⟩⟩ <;>
                      simp only [PiLp.smul_apply, smul_eq_mul]
                    · rw [h0, mul_zero]
                      rw [h0, zero_mul, zero_sub, neg_eq_zero] at hc2
                      exact (mul_eq_zero.mp hc2).resolve_left h1
                    · field_simp
                    · rw [div_mul_eq_mul_div, eq_div_iff h1]; linarith
                  · push Not at h1
                    have h2 : u 2 ≠ 0 := fun h2 => hu0 (E3_ext_iff.mpr ⟨h0, h1, h2⟩)
                    refine ⟨w 2 / u 2, E3_ext_iff.mpr ⟨?_, ?_, ?_⟩⟩ <;>
                      simp only [PiLp.smul_apply, smul_eq_mul]
                    · rw [h0, mul_zero]
                      rw [h0, zero_mul, sub_zero] at hc1
                      exact (mul_eq_zero.mp hc1).resolve_left h2
                    · rw [h1, mul_zero]
                      rw [h1, zero_mul, zero_sub, neg_eq_zero] at hc0
                      exact (mul_eq_zero.mp hc0).resolve_left h2
                    · field_simp
              obtain ⟨t, ht⟩ := hdep
              obtain ⟨v, hv, hvu⟩ := hnonzero_orth1 u
              refine ⟨v, hv, hvu, ?_⟩
              rw [ht, real_inner_smul_right, hvu, mul_zero]
        obtain ⟨v, hv_ne, hv2, hv3⟩ := hex_orth
        have hplane : ∀ z ∈ convexHull ℝ (S : Set E3), inner ℝ v z = inner ℝ v q1 := by
          have hsub : convexHull ℝ (S : Set E3) ⊆ {z : E3 | inner ℝ v z = inner ℝ v q1} := by
            apply convexHull_min
            · intro q hq
              have hqT := hS_sub_T hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hqT
              rcases hqT with hq_eq | hq_eq | hq_eq
              · rw [hq_eq]; rfl
              · rw [hq_eq]; rw [inner_sub_right] at hv2; exact sub_eq_zero.mp hv2
              · rw [hq_eq]; rw [inner_sub_right] at hv3; exact sub_eq_zero.mp hv3
            · intro u hu y hy a' b' _ _ hab'
              simp only [Set.mem_ofPred_eq] at hu hy ⊢
              rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hu, hy, ← add_mul,
                hab', one_mul]
          exact fun z hz => hsub hz
        have hz0_eq := hplane z0 (interior_subset (hball (Metric.mem_ball_self hε)))
        set y := z0 + (ε / (2 * ‖v‖)) • v
        have hy_ball : y ∈ Metric.ball z0 ε := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : y - z0 = (ε / (2 * ‖v‖)) • v := by simp [y]
          rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
          have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
          have : ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp
          linarith
        have hy_eq := hplane y (interior_subset (hball hy_ball))
        dsimp only [y] at hy_eq
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hz0_eq] at hy_eq
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        have : 0 < ε / (2 * ‖v‖) * ‖v‖ ^ 2 := by positivity
        linarith
      refine ⟨subset_closure hx_conv, ?_⟩
      intro hx_int
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
      set y := x + (ε / (2 * ‖m‖)) • m
      have hy_ball : y ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y - x = (ε / (2 * ‖m‖)) • m := by simp [y]
        rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm_ne
        have : ε / (2 * ‖m‖) * ‖m‖ = ε / 2 := by field_simp
        linarith
      have hy_le := hconv_le y (interior_subset (hball hy_ball))
      dsimp only [y] at hy_le
      rw [inner_add_right, real_inner_smul_right, hx_eq, real_inner_self_eq_norm_sq] at hy_le
      have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm_ne
      have : 0 < ε / (2 * ‖m‖) * ‖m‖ ^ 2 := by positivity
      linarith
    · have hsub : convexHull ℝ (T : Set E3) ⊆ {z : E3 | c ≤ inner ℝ n z} := by
        apply convexHull_min
        · intro p hp; exact hT_ge p hp
        · intro u hu v hv a' b' ha' hb' hab'
          simp only [Set.mem_ofPred_eq] at hu hv ⊢
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          exact convex_comb_ge ha' hb' hab' hu hv
      exact hsub hxT

/-- The cap face index triples of `M` for plane `cZ ≤ dotZ nZ v`. -/
@[expose] def IntMesh.capTrisZ (M : IntMesh) (nZ : Vec3Z) (cZ : ℤ) : List (ℕ × ℕ × ℕ) :=
  let tree := BitTree.ofList M.verts
  M.tris.filter fun (a, b, c) =>
    decide (cZ ≤ dotZ nZ (tree.getD a (0, 0, 0))) &&
    decide (cZ ≤ dotZ nZ (tree.getD b (0, 0, 0))) &&
    decide (cZ ≤ dotZ nZ (tree.getD c (0, 0, 0)))

/-- Decidable check for cap plane `⟪toE3Raw nZ, x⟫ ≥ cZ / M.scale` on an `IntMesh`:
verifies no face straddles the plane strictly and every boundary vertex/edge on `dotZ nZ p = cZ`
belongs to some cap face (all vertices with `cZ ≤ dotZ nZ p`). -/
@[expose] def IntMesh.checkCapZ (M : IntMesh) (nZ : Vec3Z) (cZ : ℤ) : Bool :=
  let tree := BitTree.ofList M.verts
  let val (i : ℕ) : ℤ := dotZ nZ (tree.getD i (0, 0, 0))
  let capTris := M.capTrisZ nZ cZ
  let hasPair (i j : ℕ) : Bool :=
    capTris.any fun (a, b, c) =>
      ((i == a) || (i == b) || (i == c)) && ((j == a) || (j == b) || (j == c))
  M.tris.all fun (a, b, c) =>
    let va := val a
    let vb := val b
    let vc := val c
    let noStraddle :=
      (decide (cZ ≤ va) && decide (cZ ≤ vb) && decide (cZ ≤ vc)) ||
      (decide (va ≤ cZ) && decide (vb ≤ cZ) && decide (vc ≤ cZ))
    let bdyOk :=
      (!(va == cZ) || hasPair a a) &&
      (!(vb == cZ) || hasPair b b) &&
      (!(vc == cZ) || hasPair c c) &&
      (!(va == cZ && vb == cZ) || hasPair a b) &&
      (!(vb == cZ && vc == cZ) || hasPair b c) &&
      (!(vc == cZ && va == cZ) || hasPair c a)
    noStraddle && bdyOk

/-- Identify `capFaces M.vertSet n c` with `(M.capTrisZ nZ cZ).map M.triFinset |>.toFinset`
when `n = s • toE3Raw nZ` (`s > 0`) and `c = s * (cZ : ℝ) / M.scale`. -/
theorem IntMesh.capFaces_eq_of_plane (M : IntMesh) (nZ : Vec3Z) (cZ : ℤ)
    {s : ℝ} (hs : 0 < s)
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true) :
    capFaces M.vertSet (s • toE3Raw nZ) (s * (cZ : ℝ) / (M.scale : ℝ)) =
      ((M.capTrisZ nZ cZ).map M.triFinset).toFinset := by
  classical
  have hinner_pt : ∀ i : ℕ,
      inner ℝ (s • toE3Raw nZ) (M.pt i) = s * (dotZ nZ (M.ptZ i) : ℝ) / (M.scale : ℝ) := by
    intro i
    unfold IntMesh.pt IntMesh.toE3
    rw [real_inner_smul_left, real_inner_smul_right, inner_toE3Raw]
    ring
  have hle_iff : ∀ i : ℕ,
      s * (cZ : ℝ) / (M.scale : ℝ) ≤ inner ℝ (s • toE3Raw nZ) (M.pt i) ↔
        cZ ≤ dotZ nZ (M.ptZ i) := by
    intro i
    rw [hinner_pt i]
    have hpos : 0 < s / (M.scale : ℝ) := div_pos hs M.scale_pos_real
    have h1 : s * (cZ : ℝ) / (M.scale : ℝ) = (s / (M.scale : ℝ)) * (cZ : ℝ) := by ring
    have h2 : s * (dotZ nZ (M.ptZ i) : ℝ) / (M.scale : ℝ) =
        (s / (M.scale : ℝ)) * (dotZ nZ (M.ptZ i) : ℝ) := by ring
    rw [h1, h2, mul_le_mul_iff_right₀ hpos]
    exact Int.cast_le
  rw [capFaces, M.faces_eq_faceFinsets_of_checks hstruct hconv]
  ext T
  simp only [Finset.mem_filter, IntMesh.faceFinsets, IntMesh.capTrisZ,
    List.mem_toFinset, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, BitTree.getD_ofList]
  constructor
  · rintro ⟨⟨⟨a, b, c⟩, ht, rfl⟩, hall⟩
    refine ⟨(a, b, c), ⟨ht, ?_⟩, rfl⟩
    have ha := (hle_iff a).mp (hall (M.pt a) (by simp [IntMesh.triFinset]))
    have hb := (hle_iff b).mp (hall (M.pt b) (by simp [IntMesh.triFinset]))
    have hc := (hle_iff c).mp (hall (M.pt c) (by simp [IntMesh.triFinset]))
    exact ⟨⟨ha, hb⟩, hc⟩
  · rintro ⟨⟨a, b, c⟩, ⟨ht, ⟨ha, hb⟩, hc⟩, rfl⟩
    refine ⟨⟨(a, b, c), ht, rfl⟩, ?_⟩
    intro p hp
    simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (hle_iff a).mpr ha
    · exact (hle_iff b).mpr hb
    · exact (hle_iff c).mpr hc

/-- Convenience wrapper: connected development for `capFaces M.vertSet (s • toE3Raw nZ) (s * cZ / M.scale)`. -/
theorem IntMesh.exists_connected_development_cap_of_checks (M : IntMesh)
    (nZ : Vec3Z) (cZ : ℤ) {s : ℝ} (hs : 0 < s)
    (tree : List (ℕ × ℕ))
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    (hcheck : checkDualTree (M.capTrisZ nZ cZ) tree = true) :
    ∃ φ, IsDevelopment (capFaces M.vertSet (s • toE3Raw nZ) (s * (cZ : ℝ) / (M.scale : ℝ))) φ ∧
      IsConnected (capFaces M.vertSet (s • toE3Raw nZ) (s * (cZ : ℝ) / (M.scale : ℝ))) φ := by
  rw [M.capFaces_eq_of_plane nZ cZ hs hstruct hconv]
  simp only [IntMesh.checkStructure, Bool.and_eq_true, decide_eq_true_eq] at hstruct
  obtain ⟨⟨⟨⟨⟨⟨_, hdist⟩, hval⟩, _⟩, _⟩, _⟩, _⟩ := hstruct
  exact M.exists_connected_development_of_dualTree (M.capTrisZ nZ cZ) tree
    (M.verts_nodup_of_check hdist)
    (fun t ht => M.trisValid_spec hval (List.mem_filter.mp ht).1) hcheck

/-- Certify `IsCap M.vertSet (s • toE3Raw nZ) (s * cZ / M.scale)` via `M.checkCapZ nZ cZ = true`. -/
theorem IntMesh.isCap_of_checkCapZ (M : IntMesh) (nZ : Vec3Z) (cZ : ℤ)
    {s : ℝ} (hs : 0 < s)
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    (hcap : M.checkCapZ nZ cZ = true) :
    IsCap M.vertSet (s • toE3Raw nZ) (s * (cZ : ℝ) / (M.scale : ℝ)) := by
  classical
  have hpoly := M.isTriangulatedPolytope_of_checks hstruct hconv
  have hfaces := M.faces_eq_faceFinsets_of_checks hstruct hconv
  have hcapFaces := M.capFaces_eq_of_plane nZ cZ hs hstruct hconv
  have hinner_pt : ∀ i : ℕ,
      inner ℝ (s • toE3Raw nZ) (M.pt i) = s * (dotZ nZ (M.ptZ i) : ℝ) / (M.scale : ℝ) := by
    intro i
    unfold IntMesh.pt IntMesh.toE3
    rw [real_inner_smul_left, real_inner_smul_right, inner_toE3Raw]
    ring
  have hpos : 0 < s / (M.scale : ℝ) := div_pos hs M.scale_pos_real
  have hle_iff : ∀ i : ℕ,
      s * (cZ : ℝ) / (M.scale : ℝ) ≤ inner ℝ (s • toE3Raw nZ) (M.pt i) ↔
        cZ ≤ dotZ nZ (M.ptZ i) := by
    intro i; rw [hinner_pt i]
    have h1 : s * (cZ : ℝ) / (M.scale : ℝ) = (s / (M.scale : ℝ)) * (cZ : ℝ) := by ring
    have h2 : s * (dotZ nZ (M.ptZ i) : ℝ) / (M.scale : ℝ) =
        (s / (M.scale : ℝ)) * (dotZ nZ (M.ptZ i) : ℝ) := by ring
    rw [h1, h2, mul_le_mul_iff_right₀ hpos]; exact Int.cast_le
  have hge_iff : ∀ i : ℕ,
      inner ℝ (s • toE3Raw nZ) (M.pt i) ≤ s * (cZ : ℝ) / (M.scale : ℝ) ↔
        dotZ nZ (M.ptZ i) ≤ cZ := by
    intro i; rw [hinner_pt i]
    have h1 : s * (cZ : ℝ) / (M.scale : ℝ) = (s / (M.scale : ℝ)) * (cZ : ℝ) := by ring
    have h2 : s * (dotZ nZ (M.ptZ i) : ℝ) / (M.scale : ℝ) =
        (s / (M.scale : ℝ)) * (dotZ nZ (M.ptZ i) : ℝ) := by ring
    rw [h1, h2, mul_le_mul_iff_right₀ hpos]; exact Int.cast_le
  have heq_iff : ∀ i : ℕ,
      inner ℝ (s • toE3Raw nZ) (M.pt i) = s * (cZ : ℝ) / (M.scale : ℝ) ↔
        dotZ nZ (M.ptZ i) = cZ := by
    intro i; rw [hinner_pt i]
    have h1 : s * (cZ : ℝ) / (M.scale : ℝ) = (s / (M.scale : ℝ)) * (cZ : ℝ) := by ring
    have h2 : s * (dotZ nZ (M.ptZ i) : ℝ) / (M.scale : ℝ) =
        (s / (M.scale : ℝ)) * (dotZ nZ (M.ptZ i) : ℝ) := by ring
    rw [h1, h2, mul_right_inj' (ne_of_gt hpos)]; exact Int.cast_inj
  unfold IntMesh.checkCapZ at hcap
  simp only [List.all_eq_true, Bool.and_eq_true, BitTree.getD_ofList] at hcap
  have hfrom_any : ∀ i j : ℕ,
      ((M.capTrisZ nZ cZ).any fun (a', b', c') =>
        ((i == a') || (i == b') || (i == c')) && ((j == a') || (j == b') || (j == c'))) = true →
      ∃ T' ∈ capFaces M.vertSet (s • toE3Raw nZ) (s * (cZ : ℝ) / (M.scale : ℝ)),
        M.pt i ∈ T' ∧ M.pt j ∈ T' := by
    intro i j hany
    rw [List.any_eq_true] at hany
    obtain ⟨⟨a', b', c'⟩, ht', hmem'⟩ := hany
    refine ⟨M.triFinset (a', b', c'), ?_, ?_, ?_⟩
    · rw [hcapFaces, List.mem_toFinset]
      exact List.mem_map_of_mem ht'
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmem'
      simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases hmem'.1 with (rfl | rfl) | rfl <;> tauto
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmem'
      simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases hmem'.2 with (rfl | rfl) | rfl <;> tauto
  have hfrom_any_sym : ∀ i j : ℕ,
      ((M.capTrisZ nZ cZ).any fun (a', b', c') =>
        ((j == a') || (j == b') || (j == c')) && ((i == a') || (i == b') || (i == c'))) = true →
      ∃ T' ∈ capFaces M.vertSet (s • toE3Raw nZ) (s * (cZ : ℝ) / (M.scale : ℝ)),
        M.pt i ∈ T' ∧ M.pt j ∈ T' := by
    intro i j hany
    obtain ⟨T', hT', hj, hi⟩ := hfrom_any j i hany
    exact ⟨T', hT', hi, hj⟩
  have hbool_imp1 : ∀ {b1 b2 : Bool}, (!b1 || b2) = true → b1 = true → b2 = true := by
    intro b1 b2 h h1; simp [h1] at h; exact h
  apply isCap_of_plane_conditions M.vertSet (s • toE3Raw nZ) (s * (cZ : ℝ) / (M.scale : ℝ)) hpoly
  · intro T hT
    rw [hfaces, IntMesh.faceFinsets, List.mem_toFinset, List.mem_map] at hT
    obtain ⟨⟨a, b, c⟩, ht, rfl⟩ := hT
    have h1 := (hcap (a, b, c) ht).1
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ⟨⟨ha, hb⟩, hc⟩ | ⟨⟨ha, hb⟩, hc⟩
    · left
      intro p hp
      simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact (hle_iff a).mpr ha
      · exact (hle_iff b).mpr hb
      · exact (hle_iff c).mpr hc
    · right
      intro p hp
      simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact (hge_iff a).mpr ha
      · exact (hge_iff b).mpr hb
      · exact (hge_iff c).mpr hc
  · intro T hT p hp q hq hpeq hqeq
    rw [hfaces, IntMesh.faceFinsets, List.mem_toFinset, List.mem_map] at hT
    obtain ⟨⟨a, b, c⟩, ht, rfl⟩ := hT
    have h2 := (hcap (a, b, c) ht).2
    simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · have ha : (dotZ nZ (M.ptZ a) == cZ) = true := beq_iff_eq.mpr ((heq_iff a).mp hpeq)
      exact hfrom_any a a (hbool_imp1 h2.1.1.1.1.1 ha)
    · have ha : (dotZ nZ (M.ptZ a) == cZ) = true := beq_iff_eq.mpr ((heq_iff a).mp hpeq)
      have hb : (dotZ nZ (M.ptZ b) == cZ) = true := beq_iff_eq.mpr ((heq_iff b).mp hqeq)
      exact hfrom_any a b (hbool_imp1 h2.1.1.2 (Bool.and_eq_true _ _ |>.mpr ⟨ha, hb⟩))
    · have ha : (dotZ nZ (M.ptZ a) == cZ) = true := beq_iff_eq.mpr ((heq_iff a).mp hpeq)
      have hc : (dotZ nZ (M.ptZ c) == cZ) = true := beq_iff_eq.mpr ((heq_iff c).mp hqeq)
      exact hfrom_any_sym a c (hbool_imp1 h2.2 (Bool.and_eq_true _ _ |>.mpr ⟨hc, ha⟩))
    · have hb : (dotZ nZ (M.ptZ b) == cZ) = true := beq_iff_eq.mpr ((heq_iff b).mp hpeq)
      have ha : (dotZ nZ (M.ptZ a) == cZ) = true := beq_iff_eq.mpr ((heq_iff a).mp hqeq)
      exact hfrom_any_sym b a (hbool_imp1 h2.1.1.2 (Bool.and_eq_true _ _ |>.mpr ⟨ha, hb⟩))
    · have hb : (dotZ nZ (M.ptZ b) == cZ) = true := beq_iff_eq.mpr ((heq_iff b).mp hpeq)
      exact hfrom_any b b (hbool_imp1 h2.1.1.1.1.2 hb)
    · have hb : (dotZ nZ (M.ptZ b) == cZ) = true := beq_iff_eq.mpr ((heq_iff b).mp hpeq)
      have hc : (dotZ nZ (M.ptZ c) == cZ) = true := beq_iff_eq.mpr ((heq_iff c).mp hqeq)
      exact hfrom_any b c (hbool_imp1 h2.1.2 (Bool.and_eq_true _ _ |>.mpr ⟨hb, hc⟩))
    · have hc : (dotZ nZ (M.ptZ c) == cZ) = true := beq_iff_eq.mpr ((heq_iff c).mp hpeq)
      have ha : (dotZ nZ (M.ptZ a) == cZ) = true := beq_iff_eq.mpr ((heq_iff a).mp hqeq)
      exact hfrom_any c a (hbool_imp1 h2.2 (Bool.and_eq_true _ _ |>.mpr ⟨hc, ha⟩))
    · have hc : (dotZ nZ (M.ptZ c) == cZ) = true := beq_iff_eq.mpr ((heq_iff c).mp hpeq)
      have hb : (dotZ nZ (M.ptZ b) == cZ) = true := beq_iff_eq.mpr ((heq_iff b).mp hqeq)
      exact hfrom_any_sym c b (hbool_imp1 h2.1.2 (Bool.and_eq_true _ _ |>.mpr ⟨hb, hc⟩))
    · have hc : (dotZ nZ (M.ptZ c) == cZ) = true := beq_iff_eq.mpr ((heq_iff c).mp hpeq)
      exact hfrom_any c c (hbool_imp1 h2.1.1.1.2 hc)

/-- Convenience specialization for vertical caps `IsCap M.vertSet e₃ (cZ / M.scale)`. -/
theorem IntMesh.isCap_e3_of_check (M : IntMesh) (cZ : ℤ)
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    (hcap : M.checkCapZ (0, 0, 1) cZ = true) :
    IsCap M.vertSet e₃ ((cZ : ℝ) / (M.scale : ℝ)) := by
  have he3 : (1 : ℝ) • toE3Raw (0, 0, 1) = e₃ := by
    rw [one_smul, E3_ext_iff]
    simp [e₃]
  have hc : (1 : ℝ) * (cZ : ℝ) / (M.scale : ℝ) = (cZ : ℝ) / (M.scale : ℝ) := by ring
  rw [← he3, ← hc]
  exact M.isCap_of_checkCapZ (0, 0, 1) cZ zero_lt_one hstruct hconv hcap

/-- Check that every triangle in `ts` has outward face normal with cosine `> c_num / c_den`
relative to `nZ`. -/
@[expose] def checkTilt (verts : List Vec3Z) (ts : List (ℕ × ℕ × ℕ))
    (nZ : Vec3Z) (c_num : ℤ) (c_den : ℕ) : Bool :=
  let tree := BitTree.ofList verts
  ts.all fun (a, b, c) =>
    let nf := faceNormalZ (tree.getD a (0, 0, 0)) (tree.getD b (0, 0, 0)) (tree.getD c (0, 0, 0))
    cosGtZ nf nZ c_num c_den

/-- Certify `TiltLT M.vertSet (s • toE3Raw nZ) (s * cZ / M.scale) δ` via `checkTilt`. -/
theorem IntMesh.tiltLT_of_cos_gt (M : IntMesh) (nZ : Vec3Z) (cZ : ℤ)
    {s δ : ℝ} (hs : 0 < s) (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi)
    {c_num : ℤ} {c_den : ℕ} (hden : 0 < c_den)
    (hcos : Real.cos δ ≤ (c_num : ℝ) / (c_den : ℝ))
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    (htilt : checkTilt M.verts (M.capTrisZ nZ cZ) nZ c_num c_den = true) :
    TiltLT M.vertSet (s • toE3Raw nZ) (s * (cZ : ℝ) / (M.scale : ℝ)) δ := by
  classical
  have hcapFaces := M.capFaces_eq_of_plane nZ cZ hs hstruct hconv
  simp only [IntMesh.checkStructure, Bool.and_eq_true, decide_eq_true_eq] at hstruct
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hq0⟩, _⟩, _⟩, _⟩ := hstruct
  intro T hT
  rw [hcapFaces, List.mem_toFinset, List.mem_map] at hT
  obtain ⟨t, ht_cap, rfl⟩ := hT
  have ht_tris : t ∈ M.tris := (List.mem_filter.mp ht_cap).1
  simp only [checkTilt, List.all_eq_true] at htilt
  have hgt := htilt t ht_cap
  simp only [BitTree.getD_ofList] at hgt
  set nf := M.realNormal t
  have hnf_ne : nf ≠ 0 := M.realNormal_ne_zero_of_q0 hq0 ht_tris
  have hnf_pos : 0 < ‖nf‖ := norm_pos_iff.mpr hnf_ne
  set ν := ‖nf‖⁻¹ • nf
  set b := ‖nf‖⁻¹ * M.realOffset t
  refine ⟨ν, b, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hnf_pos)),
      inv_mul_cancel₀ (ne_of_gt hnf_pos)]
  · intro p hp
    have heq := M.inner_realNormal_eq_realOffset t
    rw [real_inner_smul_left]
    simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [heq.1]
    · rw [heq.2.1]
    · rw [heq.2.2]
  · intro p hp hpnot
    rw [real_inner_smul_left]
    exact mul_lt_mul_of_pos_left
      (M.inner_realNormal_lt_of_not_mem_tri (hconv t ht_tris) hp hpnot) (inv_pos.mpr hnf_pos)
  · have hscale_pos : 0 < (M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹ :=
      mul_pos (inv_pos.mpr M.scale_pos_real) (inv_pos.mpr M.scale_pos_real)
    have hν_eq : ν = (‖nf‖⁻¹ * ((M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹)) • toE3Raw (M.faceNormal t) := by
      dsimp only [ν, nf]
      rw [M.realNormal_eq_smul_faceNormal, smul_smul]
    have hang_eq : InnerProductGeometry.angle ν (s • toE3Raw nZ) =
        InnerProductGeometry.angle (toE3Raw (M.faceNormal t)) (toE3Raw nZ) := by
      rw [hν_eq]
      set c1 := ‖nf‖⁻¹ * ((M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹)
      have hc1 : 0 < c1 := mul_pos (inv_pos.mpr hnf_pos) hscale_pos
      unfold InnerProductGeometry.angle
      rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
        Real.norm_of_nonneg (le_of_lt hc1), Real.norm_of_nonneg (le_of_lt hs)]
      congr 1
      have hc1_ne : c1 ≠ 0 := ne_of_gt hc1
      have hs_ne : s ≠ 0 := ne_of_gt hs
      have hmul : c1 * (s * inner ℝ (toE3Raw (M.faceNormal t)) (toE3Raw nZ)) /
          (c1 * ‖toE3Raw (M.faceNormal t)‖ * (s * ‖toE3Raw nZ‖)) =
          (c1 * s) * inner ℝ (toE3Raw (M.faceNormal t)) (toE3Raw nZ) /
          ((c1 * s) * (‖toE3Raw (M.faceNormal t)‖ * ‖toE3Raw nZ‖)) := by ring
      rw [hmul, mul_div_mul_left _ _ (mul_ne_zero hc1_ne hs_ne)]
    rw [hang_eq]
    unfold InnerProductGeometry.angle
    rw [← Real.arccos_cos hδ0 hδpi]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos δ)
      (lt_of_le_of_lt hcos (cosGtZ_spec hden hgt))
      (div_le_one_of_le₀ (real_inner_le_norm _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

end Durer
