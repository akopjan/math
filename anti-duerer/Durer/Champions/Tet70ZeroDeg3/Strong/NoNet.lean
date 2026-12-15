module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Tet70ZeroDeg3.Strong.Data
public import Durer.Champions.Tet70ZeroDeg3.Strong.GeomCert
public import Durer.Champions.Tet70ZeroDeg3.Strong.Clauses
public import Durer.Champions.Tet70ZeroDeg3.Strong.OrigCert0
public import Durer.Champions.Tet70ZeroDeg3.Strong.OrigCert1
public import Durer.Champions.Tet70ZeroDeg3.Strong.OrigCert2
public import Durer.Champions.Tet70ZeroDeg3.Strong.OrigCert3
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay0
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay1
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay2
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay3
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay4
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay5
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay6
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay7
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay8
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay9
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay10
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay11
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay12
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay13
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay14
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay15
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay16
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay17
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay18
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay19
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay20
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay21
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay22
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay23
public import Durer.Champions.Tet70ZeroDeg3.Strong.Replay24

public section

namespace Durer.Champions.Tet70ZeroDeg3.Strong

open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge

theorem hCap_noNet :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → HasNoNet (capAC.capFaceFinsets CapFrame.vertical s) := by
  apply asymptotic_cap_hasNoNet_of_chunked_lrat capAC CapFrame.vertical
    (valOfAsymForest capC capFanSpecs capVarOf) clauseDB nOrig nTotal (by decide)
  · intro par hrim hnoA hnoB j hj
    have hnOrig : nOrig = 2965 := rfl
    have hsc_pos : 0 < capEdgeScale := by decide
    have hchunk := checkOrigRange_sound (A := 1) (B := 1) (hA := by decide) (hB := by decide)
      (C := capC) (PR := capPR) (ZR := capZR)
      (hden := hDen) (hdist := hDist) (hpos := hPos) (hfdist := hFDist) (hshared := hShared) (hopp := hOpp)
      capGradR capNbrs capLeftF capKapR capKapDen capFanSpecs capVarOf capEdgeWLo clauseDB
      hGrad hNbrs hLeftF hKap hsc_pos hEdgeW hFanSpecs hrim hnoA hnoB
    by_cases h0 : j < 2293
    · exact hchunk 2293 0 hOrigChunk_0 j (by omega) h0
    by_cases h1 : j < 2673
    · exact hchunk 380 2293 hOrigChunk_1 j (by omega) h1
    by_cases h2 : j < 2913
    · exact hchunk 240 2673 hOrigChunk_2 j (by omega) h2
    · exact hchunk 52 2913 hOrigChunk_3 j (by omega) (by omega)
  · intro ν h0
    have hr0 := hReplay_0 ν h0
    have hr1 := hReplay_1 ν hr0
    have hr2 := hReplay_2 ν hr1
    have hr3 := hReplay_3 ν hr2
    have hr4 := hReplay_4 ν hr3
    have hr5 := hReplay_5 ν hr4
    have hr6 := hReplay_6 ν hr5
    have hr7 := hReplay_7 ν hr6
    have hr8 := hReplay_8 ν hr7
    have hr9 := hReplay_9 ν hr8
    have hr10 := hReplay_10 ν hr9
    have hr11 := hReplay_11 ν hr10
    have hr12 := hReplay_12 ν hr11
    have hr13 := hReplay_13 ν hr12
    have hr14 := hReplay_14 ν hr13
    have hr15 := hReplay_15 ν hr14
    have hr16 := hReplay_16 ν hr15
    have hr17 := hReplay_17 ν hr16
    have hr18 := hReplay_18 ν hr17
    have hr19 := hReplay_19 ν hr18
    have hr20 := hReplay_20 ν hr19
    have hr21 := hReplay_21 ν hr20
    have hr22 := hReplay_22 ν hr21
    have hr23 := hReplay_23 ν hr22
    have hr24 := hReplay_24 ν hr23
    exact hr24
  · exact hEmptyClause

end Durer.Champions.Tet70ZeroDeg3.Strong

end
