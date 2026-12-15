module

public import FlatDurer.Blueprint

public section

/-!
# Ancestors in a rim forest

`Anc par x z`: `x` is reached from `z` by finitely many steps towards the rim.  For a rim forest
(`IsRimForest`) every chain from a template row reaches the rim within 68 steps, so the truncated
Boolean test `ancB` of the blueprint agrees with `Anc`; parents are never descendants; and two
children of the same vertex have no common descendant.
-/

namespace FlatDurer.Cert

open FlatDurer

/-- `x` is `z` or an ancestor of `z`. -/
@[expose] def Anc (par : ℕ → ℕ) (x z : ℕ) : Prop := ∃ n, (pstep par)^[n] z = x

theorem anc_self (par : ℕ → ℕ) (z : ℕ) : Anc par z z := ⟨0, rfl⟩

theorem anc_step_iff (par : ℕ → ℕ) (x z : ℕ) : Anc par x z ↔ x = z ∨ Anc par x (pstep par z) := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => left; exact hn.symm
    | succ n => right; exact ⟨n, by rw [Function.iterate_succ_apply] at hn; exact hn⟩
  · rintro (rfl | ⟨n, hn⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩

theorem pstep_rim {par : ℕ → ℕ} {z : ℕ} (h : z < 3) : pstep par z = z := by simp [pstep, h]

theorem pstep_int {par : ℕ → ℕ} {z : ℕ} (h : 3 ≤ z) : pstep par z = par z := by
  unfold pstep
  split
  · omega
  · rfl

theorem iterate_rim {par : ℕ → ℕ} {z : ℕ} (h : z < 3) (n : ℕ) : (pstep par)^[n] z = z :=
  Function.iterate_fixed (pstep_rim h) n

theorem anc_rim_iff {par : ℕ → ℕ} {x z : ℕ} (h : z < 3) : Anc par x z ↔ x = z :=
  ⟨fun ⟨n, hn⟩ => by rw [iterate_rim h] at hn; exact hn.symm, fun e => e ▸ anc_self _ _⟩

/-- Step from an interior vertex: `x` is an ancestor-or-self of `z` iff `x = z` or `x` is an
ancestor-or-self of the parent. -/
theorem anc_par_iff {par : ℕ → ℕ} {x z : ℕ} (h : 3 ≤ z) : Anc par x z ↔ x = z ∨ Anc par x (par z) := by
  rw [anc_step_iff, pstep_int h]

section forest

variable {par : ℕ → ℕ} (hpar : IsRimForest par)
include hpar

theorem par_lt {w : ℕ} (hw : tInterior w) : par w < 71 := (hpar.1 w hw).2

theorem pstep_lt {w : ℕ} (hw : w < 71) : pstep par w < 71 := by
  by_cases h : w < 3
  · rw [pstep_rim h]; exact hw
  · rw [pstep_int (by omega)]; exact par_lt hpar ⟨by omega, hw⟩

theorem iterate_lt {w : ℕ} (hw : w < 71) (n : ℕ) : (pstep par)^[n] w < 71 := by
  induction n generalizing w with
  | zero => exact hw
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (pstep_lt hpar hw)

theorem ht_iter (ht : ℕ → ℕ) (hht : ∀ v, tInterior v → ht (par v) < ht v) :
    ∀ n w, w < 71 → 3 ≤ (pstep par)^[n + 1] w → ht ((pstep par)^[n + 1] w) < ht w := by
  intro n
  induction n with
  | zero =>
    intro w hw h3
    simp only [zero_add, Function.iterate_one] at h3 ⊢
    by_cases hr : w < 3
    · rw [pstep_rim hr] at h3; omega
    · rw [pstep_int (by omega)] at h3 ⊢
      exact hht w ⟨by omega, hw⟩
  | succ n ih =>
    intro w hw h3
    rw [Function.iterate_succ_apply] at h3 ⊢
    by_cases hr : w < 3
    · rw [pstep_rim hr, iterate_rim hr] at h3; omega
    · rw [pstep_int (by omega)] at h3 ⊢
      exact lt_trans (ih (par w) (par_lt hpar ⟨by omega, hw⟩) h3) (hht w ⟨by omega, hw⟩)

/-- A parent is never a descendant. -/
theorem not_anc_par {z : ℕ} (hz : tInterior z) : ¬ Anc par z (par z) := by
  rintro ⟨n, hn⟩
  obtain ⟨ht, hht⟩ := hpar.2
  cases n with
  | zero => have := hht z hz; simp only [Function.iterate_zero, id] at hn; rw [hn] at this; omega
  | succ m =>
    have h1 := ht_iter hpar ht hht m (par z) (par_lt hpar hz) (by rw [hn]; exact hz.1)
    rw [hn] at h1
    have := hht z hz
    omega

/-- Every chain reaches the rim within 68 steps. -/
theorem iterate_68 {w : ℕ} (hw : w < 71) : (pstep par)^[68] w < 3 := by
  by_contra hc
  obtain ⟨ht, hht⟩ := hpar.2
  have hall : ∀ k, k ≤ 68 → 3 ≤ (pstep par)^[k] w := by
    intro k hk
    by_contra hk3
    have e : (pstep par)^[68] w = (pstep par)^[68 - k] ((pstep par)^[k] w) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    rw [e, iterate_rim (by omega)] at hc
    exact hk3 (by omega)
  have hinj : Set.InjOn (fun k => (pstep par)^[k] w) (Finset.range 69 : Set ℕ) := by
    intro k hk k' hk' heq
    simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
    simp only at heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have e : (pstep par)^[k'] w = (pstep par)^[(k' - k - 1) + 1] ((pstep par)^[k] w) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      have h1 := ht_iter hpar ht hht (k' - k - 1) _ (iterate_lt hpar hw k)
        (by rw [← e]; exact hall k' (by omega))
      rw [← e, heq] at h1; omega
    · have e : (pstep par)^[k] w = (pstep par)^[(k - k' - 1) + 1] ((pstep par)^[k'] w) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      have h1 := ht_iter hpar ht hht (k - k' - 1) _ (iterate_lt hpar hw k')
        (by rw [← e]; exact hall k (by omega))
      rw [← e, heq] at h1; omega
  have hsub : (Finset.range 69).image (fun k => (pstep par)^[k] w) ⊆ Finset.Ico 3 71 := by
    intro v hv
    simp only [Finset.mem_image, Finset.mem_range] at hv
    obtain ⟨k, hk, rfl⟩ := hv
    simp only [Finset.mem_Ico]
    exact ⟨hall k (by omega), iterate_lt hpar hw k⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at this
  simp at this

/-- The truncated test of the blueprint is the ancestor relation. -/
theorem ancB_iff {x z : ℕ} (hz : z < 71) : ancB par x z = true ↔ Anc par x z := by
  unfold ancB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨n, _, hn⟩; exact ⟨n, by simpa using hn⟩
  · rintro ⟨n, hn⟩
    by_cases h : n < 72
    · exact ⟨n, List.mem_range.2 h, by simpa using hn⟩
    · refine ⟨68, List.mem_range.2 (by omega), ?_⟩
      have e : (pstep par)^[n] z = (pstep par)^[n - 68] ((pstep par)^[68] z) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      rw [e, iterate_rim (iterate_68 hpar hz)] at hn
      simpa using hn

/-- Two children of one vertex have no common descendant. -/
theorem child_unique {r c₁ c₂ z : ℕ} (h₁ : tInterior c₁) (h₂ : tInterior c₂) (hp₁ : par c₁ = r)
    (hp₂ : par c₂ = r) (ha₁ : Anc par c₁ z) (ha₂ : Anc par c₂ z) : c₁ = c₂ := by
  obtain ⟨n₁, hn₁⟩ := ha₁
  obtain ⟨n₂, hn₂⟩ := ha₂
  have key : ∀ {a b : ℕ} {m₁ m₂ : ℕ}, tInterior a → tInterior b → par a = r → par b = r →
      (pstep par)^[m₁] z = a → (pstep par)^[m₂] z = b → m₁ < m₂ → False := by
    intro a b m₁ m₂ ha hb hpa hpb e₁ e₂ hlt
    have e : (pstep par)^[m₂] z = (pstep par)^[m₂ - m₁ - 1] (pstep par ((pstep par)^[m₁] z)) := by
      rw [← Function.iterate_succ_apply, ← Function.iterate_add_apply]; congr 1; omega
    rw [e₁, pstep_int ha.1, hpa, ← hpb, e₂] at e
    exact not_anc_par hpar hb ⟨_, e.symm⟩
  rcases Nat.lt_trichotomy n₁ n₂ with h | h | h
  · exact (key h₁ h₂ hp₁ hp₂ hn₁ hn₂ h).elim
  · subst h; rw [← hn₁, ← hn₂]
  · exact (key h₂ h₁ hp₂ hp₁ hn₂ hn₁ h).elim

end forest

end FlatDurer.Cert
