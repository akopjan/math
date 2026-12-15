module

public import FlatDurer.Certificate.Tables

public section

/-! Kernel checks of the integer tables against the blueprint definitions. -/

namespace FlatDurer.Cert

open FlatDurer

theorem rowData_fst : rowData.map Prod.fst = List.range' 3 68 := by decide +kernel

theorem rowData_xy : rowData.all (fun e => e.2.1 == (templateRow e.1).1 &&
    e.2.2.1 == (templateRow e.1).2.1) = true := by decide +kernel

/-- The curvature test, as a Boolean function of a table entry: `kappa e.1 = K / kappaDen`,
cross-multiplied so that only integers are compared. -/
@[expose] def kappaOK (e : ℕ × ℤ × ℤ × ℤ) : Bool :=
  decide ((kappa e.1).num * (kappaDen : ℤ) = e.2.2.2 * ((kappa e.1).den : ℤ))

theorem rowData_kappa1 : (rowData.take 23).all kappaOK = true := by decide +kernel

theorem rowData_kappa2 : ((rowData.drop 23).take 23).all kappaOK = true := by decide +kernel

theorem rowData_kappa3 : ((rowData.drop 23).drop 23).all kappaOK = true := by decide +kernel

theorem rowData_kappa : rowData.all kappaOK = true := by
  rw [← List.take_append_drop 23 rowData, ← List.take_append_drop 23 (rowData.drop 23),
    List.all_append, List.all_append, rowData_kappa1, rowData_kappa2, rowData_kappa3]
  rfl

theorem kappaDen_pos : 0 < kappaDen := by decide +kernel

/-- The integer test gives the identity of rational numbers. -/
theorem kappa_of_kappaOK {e : ℕ × ℤ × ℤ × ℤ} (h : kappaOK e = true) :
    kappa e.1 = (e.2.2.2 : ℚ) / (kappaDen : ℚ) := by
  have hK : (kappaDen : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr kappaDen_pos.ne'
  have hd : ((kappa e.1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (kappa e.1).den_nz
  have h' : (kappa e.1).num * (kappaDen : ℤ) = e.2.2.2 * ((kappa e.1).den : ℤ) :=
    of_decide_eq_true h
  have h'' : ((kappa e.1).num : ℚ) * (kappaDen : ℚ) = (e.2.2.2 : ℚ) * ((kappa e.1).den : ℚ) := by
    exact_mod_cast h'
  rw [eq_div_iff hK]
  calc kappa e.1 * (kappaDen : ℚ)
      = ((kappa e.1).num : ℚ) / ((kappa e.1).den : ℚ) * (kappaDen : ℚ) := by rw [Rat.num_div_den]
    _ = (e.2.2.2 : ℚ) := by rw [div_mul_eq_mul_div, div_eq_iff hd]; exact h''

/-- The table, entry by entry. -/
theorem rowData_spec {e : ℕ × ℤ × ℤ × ℤ} (he : e ∈ rowData) :
    3 ≤ e.1 ∧ e.1 < 71 ∧ e.2.1 = (templateRow e.1).1 ∧ e.2.2.1 = (templateRow e.1).2.1 ∧
      kappa e.1 = (e.2.2.2 : ℚ) / (kappaDen : ℚ) := by
  have h1 : e.1 ∈ List.range' 3 68 := by rw [← rowData_fst]; exact List.mem_map_of_mem he
  rw [List.mem_range'] at h1
  have h2 := List.all_eq_true.1 rowData_xy e he
  have h3 := kappa_of_kappaOK (List.all_eq_true.1 rowData_kappa e he)
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  exact ⟨by omega, by omega, h2.1, h2.2, h3⟩

end FlatDurer.Cert
