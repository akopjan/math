module

public import FlatDurer.Blueprint

public section

/-!
# Different rows of the solid give different points

`red_solidPoint_injOn` (restatement of `solidPoint_injOn`): the squeeze by
`s > 0` is injective, `rowPoint` is injective on integer rows, and the rows of `solidTable` are
pairwise different (`solidTable_distinct`).
-/

namespace FlatDurer
namespace Reduction

theorem allDistinct_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ l : List α, allDistinct l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    refine List.nodup_cons.mpr ⟨fun ha => ?_, allDistinct_nodup l h.2⟩
    have := List.contains_iff_mem.mpr ha
    rw [h.1] at this
    exact Bool.false_ne_true this

theorem squeeze_e3_apply (s : ℝ) (x : E3) (i : Fin 3) :
    squeeze e₃ s x i = if i = 2 then s * x i else x i := by
  have he : inner ℝ e₃ x = x 2 := by
    simp [e₃, EuclideanSpace.inner_single_left]
  simp only [squeeze, he]
  fin_cases i <;> simp [e₃]
  ring

theorem rowPoint_apply (r : ℤ × ℤ × ℤ) :
    rowPoint r 0 = (r.1 : ℝ) / 2 ^ 168 ∧ rowPoint r 1 = (r.2.1 : ℝ) / 2 ^ 168 ∧
      rowPoint r 2 = (r.2.2 : ℝ) / 2 ^ 312 := by
  simp [rowPoint]

/-- Restatement of `solidPoint_injOn`. -/
theorem red_solidPoint_injOn {s : ℝ} (hs : 0 < s) {i j : ℕ} (hi : i < 276) (hj : j < 276)
    (h : solidPoint s i = solidPoint s j) : i = j := by
  have h0 := congrArg (fun v : E3 => v 0) h
  have h1 := congrArg (fun v : E3 => v 1) h
  have h2 := congrArg (fun v : E3 => v 2) h
  simp only [solidPoint, squeeze_e3_apply] at h0 h1 h2
  simp only [Fin.reduceEq, ite_false, ite_true] at h0 h1 h2
  obtain ⟨a0, a1, a2⟩ := rowPoint_apply (solidRow i)
  obtain ⟨b0, b1, b2⟩ := rowPoint_apply (solidRow j)
  rw [a0, b0] at h0
  rw [a1, b1] at h1
  rw [a2, b2] at h2
  have e0 : (solidRow i).1 = (solidRow j).1 := by
    have : ((solidRow i).1 : ℝ) = (solidRow j).1 := by
      exact (div_left_inj' (by positivity : (2 : ℝ) ^ 168 ≠ 0)).mp h0
    exact_mod_cast this
  have e1 : (solidRow i).2.1 = (solidRow j).2.1 := by
    have : ((solidRow i).2.1 : ℝ) = (solidRow j).2.1 :=
      (div_left_inj' (by positivity : (2 : ℝ) ^ 168 ≠ 0)).mp h1
    exact_mod_cast this
  have e2 : (solidRow i).2.2 = (solidRow j).2.2 := by
    have h2' := mul_left_cancel₀ hs.ne' h2
    have : ((solidRow i).2.2 : ℝ) = (solidRow j).2.2 :=
      (div_left_inj' (by positivity : (2 : ℝ) ^ 312 ≠ 0)).mp h2'
    exact_mod_cast this
  have hrow : solidRow i = solidRow j := Prod.ext e0 (Prod.ext e1 e2)
  have hnd := allDistinct_nodup solidTable solidTable_distinct
  have hlen := solidTable_length
  simp only [solidRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hi : i < _),
    List.getElem?_eq_getElem (hlen ▸ hj : j < _), Option.getD_some] at hrow
  exact (hnd.getElem_inj_iff).mp hrow

theorem rowPoint_injective : Function.Injective rowPoint := by
  intro r r' h
  obtain ⟨a0, a1, a2⟩ := rowPoint_apply r
  obtain ⟨b0, b1, b2⟩ := rowPoint_apply r'
  have h0 := congrArg (fun v : E3 => v 0) h
  have h1 := congrArg (fun v : E3 => v 1) h
  have h2 := congrArg (fun v : E3 => v 2) h
  simp only [a0, b0, a1, b1, a2, b2] at h0 h1 h2
  have e0 : (r.1 : ℝ) = r'.1 := (div_left_inj' (by positivity : (2 : ℝ) ^ 168 ≠ 0)).mp h0
  have e1 : (r.2.1 : ℝ) = r'.2.1 := (div_left_inj' (by positivity : (2 : ℝ) ^ 168 ≠ 0)).mp h1
  have e2 : (r.2.2 : ℝ) = r'.2.2 := (div_left_inj' (by positivity : (2 : ℝ) ^ 312 ≠ 0)).mp h2
  exact Prod.ext (by exact_mod_cast e0) (Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2))

/-- Restatement of `solid_card`. -/
theorem red_solid_card : solid.card = 276 := by
  have hnd := allDistinct_nodup solidTable solidTable_distinct
  rw [solid, List.toFinset_card_of_nodup (hnd.map rowPoint_injective), List.length_map,
    solidTable_length]

/-- Restatement of `solid_rational`. -/
theorem red_solid_rational : ∀ p ∈ solid, ∀ i, ∃ q : ℚ, p i = (q : ℝ) := by
  intro p hp i
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  obtain ⟨a0, a1, a2⟩ := rowPoint_apply r
  fin_cases i
  · exact ⟨(r.1 : ℚ) / 2 ^ 168, by simp only [Fin.zero_eta, a0, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast, Rat.cast_ofNat]⟩
  · exact ⟨(r.2.1 : ℚ) / 2 ^ 168, by simp only [Fin.mk_one, a1, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast, Rat.cast_ofNat]⟩
  · exact ⟨(r.2.2 : ℚ) / 2 ^ 312, by simp only [Fin.reduceFinMk, a2, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast, Rat.cast_ofNat]⟩

end Reduction
end FlatDurer
