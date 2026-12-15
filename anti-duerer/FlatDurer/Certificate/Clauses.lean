module

public import FlatDurer.Certificate.Clauses00
public import FlatDurer.Certificate.Clauses01
public import FlatDurer.Certificate.Clauses02
public import FlatDurer.Certificate.Clauses03
public import FlatDurer.Certificate.Clauses04
public import FlatDurer.Certificate.Clauses05
public import FlatDurer.Certificate.Clauses06
public import FlatDurer.Certificate.Clauses07

public section

/-!
# The clause database of the certificate

Clauses `0 … 17381` are the input clauses (justified in `Inputs*`), clauses `17382 … 62316` the lemmas of
the LRAT refutation; the last one is empty.
-/

namespace FlatDurer.Cert

@[expose] def nInput : Nat := 17382
@[expose] def nClause : Nat := 62317

/-- All clauses, packed. -/
@[expose] def clauseTree : CTree :=
  (.split 30720 (.split 14336 (.split 6144 (.split 2048 clausePart0 (.split 4096 clausePart1
  clausePart2 ) ) (.split 10240 (.split 8192 clausePart3 clausePart4 ) (.split 12288 clausePart5
  clausePart6 ) ) ) (.split 22528 (.split 18432 (.split 16384 clausePart7 clausePart8 ) (.split
  20480 clausePart9 clausePart10 ) ) (.split 26624 (.split 24576 clausePart11 clausePart12 ) (.split
  28672 clausePart13 clausePart14 ) ) ) ) (.split 47104 (.split 38912 (.split 34816 (.split 32768
  clausePart15 clausePart16 ) (.split 36864 clausePart17 clausePart18 ) ) (.split 43008 (.split
  40960 clausePart19 clausePart20 ) (.split 45056 clausePart21 clausePart22 ) ) ) (.split 55296
  (.split 51200 (.split 49152 clausePart23 clausePart24 ) (.split 53248 clausePart25 clausePart26 )
  ) (.split 59392 (.split 57344 clausePart27 clausePart28 ) (.split 61440 clausePart29 clausePart30
  ) ) ) ) )

/-- Clause `i` of the certificate, packed. -/
@[expose] noncomputable def G (i : Nat) : Nat := clauseTree.get i

end FlatDurer.Cert
