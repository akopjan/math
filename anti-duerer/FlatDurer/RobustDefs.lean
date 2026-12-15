module

public import FlatDurer.Blueprint

public section

/-!
# Robust witnesses (shared definitions)

The first-order witnesses of `Blueprint.lean` with every term made worse by
`δ · κ_z · ‖e‖₁ ‖d_z‖₁`.  Used by the all-axes theorem; proved for every rim forest by the robust
certificate (`template_witness_robust`).
-/

namespace FlatDurer
namespace AllAxes

/-- `ℓ¹` norm of a planar rational vector. -/
@[expose] def l1 (a : ℚ × ℚ) : ℚ := |a.1| + |a.2|

/-- The robustness tolerance of the certificate. -/
@[expose, irreducible] def δR : ℚ := 1 / 2 ^ 74

/-- Robust edge score: every term worsened by `δ κ_z ‖P_y − P_x‖₁ ‖P_x − P_z‖₁`. -/
@[expose] def edgeScoreR (δ : ℚ) (par : ℕ → ℕ) (x : ℕ) : ℚ :=
  (((List.range 71).filter fun z => decide (3 ≤ z) && ancB par x z).map fun z =>
    kappa z * (dot2 (sub2 (tP (par x)) (tP x)) (sub2 (tP x) (tP z)) +
      δ * l1 (sub2 (tP (par x)) (tP x)) * l1 (sub2 (tP x) (tP z)))).sum

/-- Sign of the hub displacement (`-1` if the hub's parent spoke is crossed). -/
@[expose] def hubSign (par : ℕ → ℕ) : ℚ := if par hub ∈ hubArc then -1 else 1

/-- The children of the hub whose subtrees enter `hubD`. -/
@[expose] def hubSelChildren (par : ℕ → ℕ) : List ℕ :=
  if par hub ∈ hubArc then
    hubSpokes.filter fun v => !(hubArc.contains v) && par v == hub && decide (3 ≤ v)
  else hubArc.filter fun v => par v == hub && decide (3 ≤ v)

/-- The vertices whose curvature moments enter `hubD`. -/
@[expose] def hubSel (par : ℕ → ℕ) : List ℕ :=
  (hubSelChildren par).flatMap fun v =>
    (List.range 71).filter fun z => decide (3 ≤ z) && ancB par v z

/-- Extreme generators of the cone `K_f − K_{f'}` at the hub: the open cone is
`{v | det(e₁, v) > 0 ∧ det(v, e₂) > 0}`; `e₁ = −(P₁₄ − P₃)`, `e₂ = P₄ − P₃`. -/
@[expose] def hubE1 : ℚ × ℚ := sub2 (tP hub) (tP 14)
@[expose] def hubE2 : ℚ × ℚ := sub2 (tP 4) (tP hub)

/-- Robust hub witness: `det(e₁, hubD) > 0` and `det(hubD, e₂) > 0`, every term worsened by
`δ κ_z ‖e‖₁ ‖P_z − P_r‖₁` (using `det(e, J v) = e · v`). -/
@[expose] def hubWitnessR (δ : ℚ) (par : ℕ → ℕ) : Prop :=
  0 < ((hubSel par).map fun z => kappa z *
      (hubSign par * dot2 hubE1 (sub2 (tP z) (tP hub)) - δ * l1 hubE1 * l1 (sub2 (tP z) (tP hub)))).sum ∧
  0 < ((hubSel par).map fun z => kappa z *
      (-(hubSign par) * dot2 hubE2 (sub2 (tP z) (tP hub)) - δ * l1 hubE2 * l1 (sub2 (tP z) (tP hub)))).sum

end AllAxes
end FlatDurer
