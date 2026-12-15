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

private lemma hSub_0_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 0 400 = true := by decide +kernel
private lemma hSub_0_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 400 400 = true := by decide +kernel
private lemma hSub_0_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 800 400 = true := by decide +kernel
private lemma hSub_0_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 1200 400 = true := by decide +kernel
private lemma hSub_0_4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 1600 400 = true := by decide +kernel
private lemma hSub_0_5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2000 293 = true := by decide +kernel

theorem hOrigChunk_0 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 0 2293 = true := by
  have h0 := hSub_0_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 0 800 = true :=
    checkOrigRange_cat 0 400 400 h0 hSub_0_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 0 1200 = true :=
    checkOrigRange_cat 0 800 400 h1 hSub_0_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 0 1600 = true :=
    checkOrigRange_cat 0 1200 400 h2 hSub_0_3
  have h4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 0 2000 = true :=
    checkOrigRange_cat 0 1600 400 h3 hSub_0_4
  have h5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 0 2293 = true :=
    checkOrigRange_cat 0 2000 293 h4 hSub_0_5
  exact h5

end Durer.Champions.Tet70ZeroDeg3.Strong

end
