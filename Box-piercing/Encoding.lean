module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

@[expose] public section
namespace BoxPiercing

/-- A partial Boolean word, realized by three kinds of closed intervals. -/
def lower : Option Bool → ℝ
  | none => 0
  | some false => 0
  | some true => 2

def upper : Option Bool → ℝ
  | none => 3
  | some false => 1
  | some true => 3

def boxOfWord {I : Type*} (w : I → Option Bool) : Set (I → ℝ) :=
  Set.Icc (fun i => lower (w i)) (fun i => upper (w i))

def Conflict (a b : Option Bool) : Prop :=
  ∃ s : Bool, a = some s ∧ b = some (!s)

theorem lower_le_upper (a : Option Bool) : lower a ≤ upper a := by
  rcases a with _ | a
  · norm_num [lower, upper]
  · cases a <;> norm_num [lower, upper]

theorem conflict_iff (a b : Option Bool) :
    Conflict a b ↔ upper a < lower b ∨ upper b < lower a := by
  rcases a with _ | a <;> rcases b with _ | b
  · simp [Conflict, lower, upper]
  · cases b <;> norm_num [Conflict, lower, upper]
  · cases a <;> norm_num [Conflict, lower, upper]
  · cases a <;> cases b <;> norm_num [Conflict, lower, upper]

theorem boxOfWord_disjoint {I : Type*} (w v : I → Option Bool) :
    Disjoint (boxOfWord w) (boxOfWord v) ↔ ∃ i, Conflict (w i) (v i) := by
  classical
  rw [Set.disjoint_left]
  constructor
  · intro h
    by_contra! hh
    let x : I → ℝ := fun i => max (lower (w i)) (lower (v i))
    have hw : x ∈ boxOfWord w := by
      refine ⟨fun i => le_max_left _ _, fun i => max_le (lower_le_upper _) ?_⟩
      have hn := hh i
      rw [conflict_iff, not_or, not_lt, not_lt] at hn
      exact hn.1
    have hv : x ∈ boxOfWord v := by
      refine ⟨fun i => le_max_right _ _, fun i => max_le ?_ (lower_le_upper _)⟩
      have hn := hh i
      rw [conflict_iff, not_or, not_lt, not_lt] at hn
      exact hn.2
    exact h hw hv
  · rintro ⟨i, hi⟩ x hx hy
    rw [conflict_iff] at hi
    rcases hi with h | h
    · exact (not_lt_of_ge ((hy.1 i).trans (hx.2 i))) h
    · exact (not_lt_of_ge ((hx.1 i).trans (hy.2 i))) h

/-- Every point covered by a subfamily can be replaced by a Boolean corner. -/
noncomputable def roundPoint {I : Type*} (x : I → ℝ) (i : I) : ℝ :=
  if x i ≤ 1 then 0 else 3

theorem roundPoint_mem {I : Type*} (w : I → Option Bool) (x : I → ℝ)
    (hx : x ∈ boxOfWord w) : roundPoint x ∈ boxOfWord w := by
  classical
  constructor <;> intro i
  · have h := hx.1 i
    change lower (w i) ≤ roundPoint x i
    change lower (w i) ≤ x i at h
    rw [roundPoint]
    split <;> rename_i ht
    all_goals rcases hw : w i with _ | b
    all_goals rw [hw] at h
    all_goals try norm_num [lower] at *
    all_goals cases b <;> norm_num [lower, hw] at * <;> linarith
  · have h := hx.2 i
    change roundPoint x i ≤ upper (w i)
    change x i ≤ upper (w i) at h
    rw [roundPoint]
    split <;> rename_i ht
    all_goals rcases hw : w i with _ | b
    all_goals rw [hw] at h
    all_goals try norm_num [upper] at *
    all_goals cases b <;> norm_num [upper, hw] at * <;> linarith

/-- Distinct partial words give distinct closed boxes. -/
theorem boxOfWord_injective {I : Type*} :
    Function.Injective (boxOfWord (I := I)) := by
  intro v w he
  have hlv : (fun i => lower (v i)) ∈ boxOfWord v :=
    ⟨le_rfl, fun i => lower_le_upper _⟩
  have hlw : (fun i => lower (w i)) ∈ boxOfWord w :=
    ⟨le_rfl, fun i => lower_le_upper _⟩
  have huv : (fun i => upper (v i)) ∈ boxOfWord v :=
    ⟨fun i => lower_le_upper _, le_rfl⟩
  have huw : (fun i => upper (w i)) ∈ boxOfWord w :=
    ⟨fun i => lower_le_upper _, le_rfl⟩
  rw [he] at hlv huv
  rw [← he] at hlw huw
  funext i
  have h₁ : lower (v i) = lower (w i) := le_antisymm (hlw.1 i) (hlv.1 i)
  have h₂ : upper (v i) = upper (w i) := le_antisymm (huv.2 i) (huw.2 i)
  rcases hv : v i with _ | b <;> rcases hw : w i with _ | c
  all_goals rw [hv,hw] at h₁ h₂
  all_goals try cases b
  all_goals try cases c
  all_goals norm_num [lower, upper] at *

section Tests
variable {I U H V A : Type*}

/-- A coordinate consists of a slot, its label, and at most one bit test
on each auxiliary symbol. -/
abbrev TestCoordinate (I A U H : Type*) := I × A × (U → Option (H × Bool))

/-- Exact count of the available test coordinates. -/
theorem testCoordinate_card [Fintype I] [Fintype A] [Fintype U] [Fintype H] [DecidableEq U] :
    Fintype.card (TestCoordinate I A U H) =
      Fintype.card I * (Fintype.card A * (1 + 2 * Fintype.card H)^Fintype.card U) := by
  classical
  simp [TestCoordinate, Fintype.card_fun, Nat.mul_comm, Nat.add_comm]

def Hits (C : I → Set U) (T : I → I → I → Prop)
    (i : I) (mask : U → Option (H × Bool)) : Prop :=
  ∀ j k, T i j k → ∃ u ∈ C j ∩ C k, (mask u).isSome

def Eligible (X : U → H → Bool) (s : Bool)
    (mask : U → Option (H × Bool)) : Prop :=
  ∀ u b z, mask u = some (b,z) → X u b = (if s then z else !z)

noncomputable def encodedWord (C : I → Set U) (T : I → I → I → Prop)
    (lab : I → V → A) (X : V → U → H → Bool) (sign : I → V → Bool)
    (v : V) (c : TestCoordinate I A U H) : Option Bool := by
  classical
  exact if lab c.1 v = c.2.1 ∧ Hits C T c.1 c.2.2 ∧
    Eligible (X v) (sign c.1 v) c.2.2 then some (sign c.1 v) else none

/-- The test coordinates realize exactly the required pairwise conflict rule. -/
theorem encoded_conflict_at_iff (C : I → Set U) (T : I → I → I → Prop)
    (lab : I → V → A) (X : V → U → H → Bool) (sign : I → V → Bool)
    (v w : V) (i : I) :
    (∃ (a : A) (mask : U → Option (H × Bool)), Conflict
      (encodedWord C T lab X sign v (i,a,mask)) (encodedWord C T lab X sign w (i,a,mask))) ↔
    lab i v = lab i w ∧ sign i v ≠ sign i w ∧
      ∀ j k, T i j k → ∃ u ∈ C j ∩ C k, ∃ b, X v u b ≠ X w u b := by
  classical
  constructor
  · rintro ⟨a, mask, s, hv, hw⟩
    unfold encodedWord at hv hw
    split at hv <;> try contradiction
    rename_i hv'
    split at hw <;> try contradiction
    rename_i hw'
    have hvs : sign i v = s := Option.some.inj hv
    have hws : sign i w = !s := Option.some.inj hw
    refine ⟨hv'.1.trans hw'.1.symm, ?_, ?_⟩
    · rw [hvs, hws]
      cases s <;> decide
    · intro j k hjk
      obtain ⟨u, hu, hmask⟩ := hv'.2.1 j k hjk
      cases hm : mask u with
      | none => simp [hm] at hmask
      | some t =>
        obtain ⟨b,z⟩ := t
        refine ⟨u, hu, b, ?_⟩
        rw [hv'.2.2 u b z hm, hw'.2.2 u b z hm, hvs, hws]
        cases s <;> cases z <;> decide
  · rintro ⟨hi, hs, hd⟩
    let mask : U → Option (H × Bool) := fun u =>
      if h : ∃ b, X v u b ≠ X w u b then
        some (Classical.choose h, if sign i v then X v u (Classical.choose h)
          else !(X v u (Classical.choose h)))
      else none
    have hm (u : U) (b : H) (z : Bool) (he : mask u = some (b,z)) :
        X v u b = (if sign i v then z else !z) ∧
        X w u b = (if sign i w then z else !z) := by
      unfold mask at he
      split at he
      · rename_i h
        have hd' := Classical.choose_spec h
        injection he with he
        have hb := congrArg Prod.fst he
        have hz := congrArg Prod.snd he
        simp at hb hz
        subst b
        subst z
        cases h₁ : sign i v <;> cases h₂ : sign i w <;>
          cases h₃ : X v u (Classical.choose h) <;>
          cases h₄ : X w u (Classical.choose h) <;> simp_all
      · contradiction
    have hh : Hits C T i mask := by
      intro j k hjk
      obtain ⟨u,hu,b,hb⟩ := hd j k hjk
      refine ⟨u,hu,?_⟩
      simp [mask, show ∃ b, X v u b ≠ X w u b from ⟨b,hb⟩]
    have hv : Eligible (X v) (sign i v) mask := fun u b z h => (hm u b z h).1
    have hw : Eligible (X w) (sign i w) mask := fun u b z h => (hm u b z h).2
    have hflip : sign i w = !(sign i v) := by
      cases h₁ : sign i v <;> cases h₂ : sign i w <;> simp_all
    refine ⟨lab i v, mask, sign i v, ?_, ?_⟩
    · simp [encodedWord, hh, hv]
    · simp only [encodedWord, hi, hh, hw, and_self, if_true]
      rw [hflip]

theorem encoded_conflict_iff (C : I → Set U) (T : I → I → I → Prop)
    (lab : I → V → A) (X : V → U → H → Bool) (sign : I → V → Bool)
    (v w : V) :
    (∃ c, Conflict (encodedWord C T lab X sign v c) (encodedWord C T lab X sign w c)) ↔
    ∃ i, lab i v = lab i w ∧ sign i v ≠ sign i w ∧
      ∀ j k, T i j k → ∃ u ∈ C j ∩ C k, ∃ b, X v u b ≠ X w u b := by
  constructor
  · rintro ⟨⟨i,a,mask⟩,h⟩
    exact ⟨i,(encoded_conflict_at_iff C T lab X sign v w i).mp ⟨a,mask,h⟩⟩
  · rintro ⟨i,h⟩
    obtain ⟨a,mask,hm⟩ := (encoded_conflict_at_iff C T lab X sign v w i).mpr h
    exact ⟨(i,a,mask),hm⟩

/-- Two locally compatible assignments with the same label and distinct signs
must agree on a tested intersection. -/
theorem local_prediction (C : I → Set U) (T : I → I → I → Prop)
    (lab : I → V → A) (X : V → U → H → Bool) (sign : I → V → Bool)
    (v w : V) (i : I) (corner : TestCoordinate I A U H → Bool)
    (hv : ∀ a mask b, encodedWord C T lab X sign v (i,a,mask) = some b →
      corner (i,a,mask) = b)
    (hw : ∀ a mask b, encodedWord C T lab X sign w (i,a,mask) = some b →
      corner (i,a,mask) = b)
    (hl : lab i v = lab i w) (hs : sign i v ≠ sign i w) :
    ∃ j k, T i j k ∧ ∀ u ∈ C j ∩ C k, X v u = X w u := by
  classical
  by_contra! h
  have hd : ∀ j k, T i j k → ∃ u ∈ C j ∩ C k, ∃ b, X v u b ≠ X w u b := by
    intro j k hj
    obtain ⟨u,hu,hu'⟩ := h j k hj
    obtain ⟨b,hb⟩ : ∃ b, X v u b ≠ X w u b := by
      by_contra! he
      exact hu' (funext he)
    exact ⟨u,hu,b,hb⟩
  obtain ⟨a,mask,b,hv',hw'⟩ :=
    (encoded_conflict_at_iff C T lab X sign v w i).mpr ⟨hl,hs,hd⟩
  have he := (hv a mask b hv').symm.trans (hw a mask (!b) hw')
  cases b <;> contradiction

/-- A common dummy symbol ensures every slot supplies at least one
specified coordinate. Thus different labels at some slot imply
different encoded partial words. -/
theorem encodedWord_injective (C : I → Set U) (T : I → I → I → Prop)
    (lab : I → V → A) (X : V → U → H → Bool) (sign : I → V → Bool)
    (u₀ : U) (b₀ : H)
    (hdummy : ∀ i j k, T i j k → u₀ ∈ C j ∩ C k)
    (hsep : ∀ v w, (∀ i, lab i v = lab i w) → v = w) :
    Function.Injective (encodedWord C T lab X sign) := by
  classical
  intro v w he
  apply hsep v w
  intro i
  let z := if sign i v then X v u₀ b₀ else !X v u₀ b₀
  let mask : U → Option (H × Bool) :=
    fun u => if u = u₀ then some (b₀,z) else none
  have hh : Hits C T i mask := by
    intro j k hjk
    exact ⟨u₀, hdummy i j k hjk, by simp [mask]⟩
  have hv : Eligible (X v) (sign i v) mask := by
    intro u b c hm
    by_cases hu : u = u₀
    · subst u
      simp [mask] at hm
      obtain ⟨rfl,rfl⟩ := hm
      cases hs : sign i v <;> simp [z,hs]
    · simp [mask,hu] at hm
  have hv' : encodedWord C T lab X sign v (i,lab i v,mask) = some (sign i v) := by
    simp [encodedWord,hh,hv]
  by_contra! h
  have hw' : encodedWord C T lab X sign w (i,lab i v,mask) = none := by
    simp [encodedWord,Ne.symm h]
  have H := hv'.symm.trans ((congrFun he _).trans hw')
  cases H

end Tests
end BoxPiercing
