module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Tet70ZeroDeg3.Strong.Data
public import Durer.Champions.Tet70ZeroDeg3.Strong.Clauses

public section

namespace Durer.Champions.Tet70ZeroDeg3.Strong

open Durer.AsymptoticCapBridge

private lemma checkOrigRange_cat (s c1 c2 : ℕ)
    (h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB s c1 = true)
    (h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB (s + c1) c2 = true) :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB s (c1 + c2) = true := by
  induction c1 generalizing s with
  | zero => simpa using h2
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [checkOrigRange, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih (s + 1) h1.2 (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h2)⟩

private lemma hSub_3_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2913 40 = true := by decide +kernel
private lemma hSub_3_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2953 12 = true := by decide +kernel

theorem hOrigChunk_3 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2913 52 = true := by
  have h0 := hSub_3_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2913 52 = true :=
    checkOrigRange_cat 2913 40 12 h0 hSub_3_1
  exact h1

end Durer.Champions.Tet70ZeroDeg3.Strong

end
