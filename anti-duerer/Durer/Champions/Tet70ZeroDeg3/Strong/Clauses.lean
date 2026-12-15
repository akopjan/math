module

public import Durer.Lrat
public import Durer.Champions.Tet70ZeroDeg3.Strong.Clauses0
public import Durer.Champions.Tet70ZeroDeg3.Strong.Clauses1

public section

namespace Durer.Champions.Tet70ZeroDeg3.Strong

open Durer.Cert

@[expose] def nOrig : Nat := 2965
@[expose] def nTotal : Nat := 13611

@[expose] def clauseTree : CTree := (CTree.split 12000 clauseTree_0 clauseTree_1)

@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Tet70ZeroDeg3.Strong

end
