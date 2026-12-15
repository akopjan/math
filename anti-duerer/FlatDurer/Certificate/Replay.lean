module

public import FlatDurer.Certificate.Replay00
public import FlatDurer.Certificate.Replay01
public import FlatDurer.Certificate.Replay02
public import FlatDurer.Certificate.Replay03
public import FlatDurer.Certificate.Replay04
public import FlatDurer.Certificate.Replay05
public import FlatDurer.Certificate.Replay06
public import FlatDurer.Certificate.Replay07
public import FlatDurer.Certificate.Replay08
public import FlatDurer.Certificate.Replay09
public import FlatDurer.Certificate.Replay10
public import FlatDurer.Certificate.Replay11
public import FlatDurer.Certificate.Replay12
public import FlatDurer.Certificate.Replay13
public import FlatDurer.Certificate.Replay14
public import FlatDurer.Certificate.Replay15

public section

/-! The whole LRAT replay: every clause of the certificate follows from the input clauses. -/

namespace FlatDurer.Cert

theorem replay_all (ν : Nat → Bool) (h : ∀ j, j < nInput → ClauseTrue ν (clauseOf G j)) :
    ∀ j, j < nClause → ClauseTrue ν (clauseOf G j) := by
  have h0 : ∀ j, j < 17382 → ClauseTrue ν (clauseOf G j) := h
  have h1 := upto0 ν h0
  have h2 := upto1 ν h1
  have h3 := upto2 ν h2
  have h4 := upto3 ν h3
  have h5 := upto4 ν h4
  have h6 := upto5 ν h5
  have h7 := upto6 ν h6
  have h8 := upto7 ν h7
  have h9 := upto8 ν h8
  have h10 := upto9 ν h9
  have h11 := upto10 ν h10
  have h12 := upto11 ν h11
  have h13 := upto12 ν h12
  have h14 := upto13 ν h13
  have h15 := upto14 ν h14
  have h16 := upto15 ν h15
  have h17 := upto16 ν h16
  have h18 := upto17 ν h17
  have h19 := upto18 ν h18
  have h20 := upto19 ν h19
  have h21 := upto20 ν h20
  have h22 := upto21 ν h21
  have h23 := upto22 ν h22
  have h24 := upto23 ν h23
  have h25 := upto24 ν h24
  have h26 := upto25 ν h25
  have h27 := upto26 ν h26
  have h28 := upto27 ν h27
  have h29 := upto28 ν h28
  have h30 := upto29 ν h29
  have h31 := upto30 ν h30
  have h32 := upto31 ν h31
  have h33 := upto32 ν h32
  have h34 := upto33 ν h33
  have h35 := upto34 ν h34
  have h36 := upto35 ν h35
  have h37 := upto36 ν h36
  have h38 := upto37 ν h37
  have h39 := upto38 ν h38
  have h40 := upto39 ν h39
  have h41 := upto40 ν h40
  have h42 := upto41 ν h41
  have h43 := upto42 ν h42
  have h44 := upto43 ν h43
  have h45 := upto44 ν h44
  have h46 := upto45 ν h45
  exact h46

end FlatDurer.Cert
