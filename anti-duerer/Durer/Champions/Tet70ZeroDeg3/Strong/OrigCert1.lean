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

private lemma hSub_1_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2293 180 = true := by decide +kernel
private lemma hSub_1_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2473 40 = true := by decide +kernel
private lemma hSub_1_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2513 40 = true := by decide +kernel
private lemma hSub_1_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2553 40 = true := by decide +kernel
private lemma hSub_1_4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2593 40 = true := by decide +kernel
private lemma hSub_1_5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2633 40 = true := by decide +kernel

theorem hOrigChunk_1 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2293 380 = true := by
  have h0 := hSub_1_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2293 220 = true :=
    checkOrigRange_cat 2293 180 40 h0 hSub_1_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2293 260 = true :=
    checkOrigRange_cat 2293 220 40 h1 hSub_1_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2293 300 = true :=
    checkOrigRange_cat 2293 260 40 h2 hSub_1_3
  have h4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2293 340 = true :=
    checkOrigRange_cat 2293 300 40 h3 hSub_1_4
  have h5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2293 380 = true :=
    checkOrigRange_cat 2293 340 40 h4 hSub_1_5
  exact h5

end Durer.Champions.Tet70ZeroDeg3.Strong

end
