module

public import Durer.Defs
public import Durer.AsymptoticCapBridge.TwoStrongTwoWeakBridge
public import Durer.Champions.Tet70ZeroDeg3.Strong.NoNet
public import Durer.Champions.Tet70ZeroDeg3.Weak.NoNet
public import Durer.Champions.Tet70ZeroDeg3.PolyCert

public section

/-!
# All-Time Smallest Closed 3D Counterexample to Dürer's Conjecture (`Tet70ZeroDeg3`)

Machine-verified, pure-kernel Lean 4 formalization of the **70-vertex, 136-triangle,
zero-degree-3 (`MinVertexDegreeGE S 4`)** strictly convex rational ununfoldable polyhedron.

- **2-Strong + 2-Weak Half-Turn Tetrahedron Architecture:**
  - Strong Cap 0 (`28v / 51f`, 3-rim) & half-turn image Cap 1: Mode A+B pure-RUP LRAT
    (`293,255` hints, `2,965` orig, `10,646` derived, `2` fans).
  - Weak Cap 2 + guard `g2` (`12v / 18f`, 4-rim) & half-turn image Cap 3 + `g3`:
    `61` overlapping dual paths certified at `s = 0` in `Ival 160` (zero `Nat.sqrt`, zero trig)
    and lifted continuously, plus pure-RUP LRAT (`4,836` hints, `245` orig, `385` derived).
- **Zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only.**
-/

namespace Durer.Champions.Tet70ZeroDeg3

open Durer Durer.Asymptotic Durer.AsymptoticCapBridge

/-- **All-Time Smallest Closed 3D Counterexample to Dürer's Conjecture (70v / 136f, min_deg ≥ 4):**
Exists a 70-vertex, 136-face strictly convex rational triangulated polyhedron with minimum
vertex degree `≥ 4` admitting no edge-unfolding net. -/
theorem tet70_zerodeg3_counterexample :
    ∃ S : Finset E3, S.card = 70 ∧ Durer.IsRationalPolytope S ∧
      Durer.IsTriangulatedPolytope S ∧ (Durer.faces S).card = 136 ∧
      Durer.MinVertexDegreeGE S 4 ∧ Durer.HasNoNet (Durer.faces S) := by
  have hCap0No : ∃ s_s > 0, ∀ s : ℝ, 0 < s → s ≤ s_s →
      ∀ φ, ¬ IsNet (Strong.capC.faceFinsets (fun v =>
        CapFrame.vertical.embed s (anisoRawToE2 1 1 (Strong.capPR v)) (Strong.capZR v).toR)) φ := by
    obtain ⟨s₀, hs₀, hno⟩ := Strong.hCap_noNet
    exact ⟨s₀, hs₀, fun s hs0 hs => (hno s hs0 hs).2⟩
  have hWeak2No : ∃ s_w > 0, ∀ s : ℝ, 0 ≤ s → s ≤ s_w →
      ∀ φ, ¬ IsNet (Weak.weakC.faceFinsets (fun v =>
        let j := PolyCert.vmapW2 v
        (PolyCert.pts0R j).toE3 + (s * (PolyCert.cap0Z j).toR) • mkE3 0 0 1 +
          (s * (PolyCert.cap0Z (PolyCert.rhoPerm j)).toR) • halfTurnLin PolyCert.uR.toE3 (mkE3 0 0 1))) φ := by
    apply Weak.hWeak_noNet
    · intro v; fun_prop
    · intro v
      simp only [zero_mul, zero_smul, add_zero]
      exact mem3_of_checkRawRat3MemIval (List.all_eq_true.mp PolyCert.hWeakPts0Mem v (List.mem_finRange v))
  obtain ⟨S, hV, hRat, hPoly, hF, hDeg, hNo⟩ :=
    twoStrongTwoWeak_counterexample (hnV := by decide)
      Strong.capC Weak.weakC Strong.capPR Strong.capZR Strong.capGradR
      Strong.hDen Strong.hPos Strong.hGrad
      PolyCert.vmap0 PolyCert.vmapW2 PolyCert.cap0Z
      PolyCert.mR PolyCert.uR PolyCert.q0R PolyCert.invU2
      PolyCert.pts0R PolyCert.pts0I PolyCert.q0I PolyCert.rhoPerm
      PolyCert.allTris PolyCert.cap2Tris PolyCert.g2Tri PolyCert.w2Tri PolyCert.tetDualTree
      4 (by decide)
      PolyCert.tSpan0 PolyCert.tSpan1 PolyCert.tSpan2
      PolyCert.htSpan0 PolyCert.htSpan1 PolyCert.htSpan2
      PolyCert.hTrisValid PolyCert.hClosed PolyCert.hMinDeg4 PolyCert.hDualTree
      PolyCert.hPart4 PolyCert.hHalfTurn PolyCert.hCap0Concave
      PolyCert.hWeak2Conv PolyCert.hPts0Dist PolyCert.hSpan3
      hCap0No hWeak2No
  rw [PolyCert.hAllTrisLen] at hF
  exact ⟨S, hV, hRat, hPoly, hF, hDeg, hNo⟩

/-- **Refutation of Dürer's Conjecture (`¬ Durer.DurerConjecture`)**
via the 70v/136f zero-degree-3 2-strong + 2-weak tetrahedron. -/
theorem not_durerConjecture_by_tet70 : ¬ Durer.DurerConjecture := by
  intro h
  obtain ⟨S, _, _, hPoly, _, _, hNo⟩ := tet70_zerodeg3_counterexample
  obtain ⟨φ, hφ⟩ := h S hPoly
  exact hNo.2 φ hφ

end Durer.Champions.Tet70ZeroDeg3

end
