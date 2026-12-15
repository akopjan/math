module

public import FlatDurer.AllAxes.Robust
public import FlatDurer.Analysis.Main

public section

/-!
# Robust analysis: graph surfaces over a general footprint (definitions)

A *surface* `S` is the template combinatorics with an arbitrary planar footprint `S.P`, heights
`S.H` and face gradients `S.G` (`S.G f · (P_j − P_i) = H_j − H_i`), satisfying crude metric bounds.
The development of the surface `z = √t · H` over `P` has side lengths
`|P_i − P_j|² + t (H_i − H_j)²` (`GLayout`).  Curvatures `kap`, the edge score `edgeQ` and the hub
test `HubQ` are the first-order quantities of the analysis.  The fixed-axis cells are the case
`P = Pc`, `H = (cellHP k).H`; the linearly placed cells of the all-axes solid have
`P = A'·Pc + tZ·w` (`Proof_LinearCell.lean`).
-/

namespace FlatDurer
namespace AllAxes
namespace Lin

open Analysis Complex

/-- A graph surface with template combinatorics. -/
structure Surf where
  P : ℕ → ℂ
  H : ℕ → ℝ
  G : ℕ × ℕ × ℕ → ℂ
  hG : ∀ f ∈ templateFaces, ‖G f‖ ≤ 6
  hgrad : ∀ f ∈ templateFaces, ∀ i j, tmem i f → tmem j f → cdot (G f) (P j - P i) = H j - H i
  hP : ∀ i, i < 71 → ‖P i‖ ≤ 2
  hinj : ∀ i, i < 71 → ∀ j, j < 71 → P i = P j → i = j
  hedge : ∀ u v, tIntEdgeB u v = true → (1 / 2 : ℝ) ^ 240 ≤ normSq (P u - P v)
  hface : ∀ f ∈ templateFaces, (1 / 2 : ℝ) ^ 290 ≤ cdet (P f.2.1 - P f.1) (P f.2.2 - P f.1)
  /-- Hub geometry: `e₁ = P₃ − P₁₄`, `e₂ = P₄ − P₃`, `g_w = P_w − P₃`; `g₀` and `−g₁₅` lie strictly
  inside the cone spanned by `e₁, e₂`. -/
  hhub : (1 / 2 : ℝ) ^ 60 ≤ cdet (P 3 - P 14) (P 4 - P 3) ∧
    (1 / 2 : ℝ) ^ 60 ≤ cdet (P 0 - P 3) (P 4 - P 3) ∧
    (1 / 2 : ℝ) ^ 60 ≤ cdet (P 3 - P 14) (P 0 - P 3) ∧
    (1 / 2 : ℝ) ^ 60 ≤ cdet (P 3 - P 15) (P 4 - P 3) ∧
    (1 / 2 : ℝ) ^ 60 ≤ cdet (P 3 - P 14) (P 3 - P 15)

/-- Curvature of `S` at `z`: `½ Σ_w cdet(G_{R(z,w)}, G_{L(z,w)})`. -/
@[expose] noncomputable def Surf.kap (S : Surf) (z : ℕ) : ℝ :=
  (1 / 2) * ((nbrs z).map fun w => cdet (S.G (leftFace w z)) (S.G (leftFace z w))).sum

/-- First-order edge score of the cut `x → par x`. -/
@[expose] noncomputable def Surf.edgeQ (S : Surf) (par : ℕ → ℕ) (x : ℕ) : ℝ :=
  ∑ z ∈ Sx par x, S.kap z * cdot (S.P (par x) - S.P x) (S.P x - S.P z)

/-- First-order hub test with margin `μ` (the two cone determinants of `hubD`). -/
@[expose] def Surf.HubQ (S : Surf) (par : ℕ → ℕ) (μ : ℝ) : Prop :=
  μ ≤ ((hubSel par).map fun z => S.kap z *
      (((hubSign par : ℚ) : ℝ) * cdot (S.P 3 - S.P 14) (S.P z - S.P 3))).sum ∧
  μ ≤ ((hubSel par).map fun z => S.kap z *
      (-((hubSign par : ℚ) : ℝ) * cdot (S.P 4 - S.P 3) (S.P z - S.P 3))).sum

/-- Layout hypotheses for the surface `S` at squared height scale `t`. -/
structure GLayout (S : Surf) (t : ℝ) (par : ℕ → ℕ) (Q : ℕ × ℕ × ℕ → ℕ → ℂ) : Prop where
  len : ∀ f ∈ templateFaces, ∀ i j, tmem i f → tmem j f →
    normSq (Q f i - Q f j) = normSq (S.P i - S.P j) + t * (S.H i - S.H j) ^ 2
  hinge : ∀ u v, tIntEdgeB u v = true → ¬ IsParentEdge par u v →
    Q (leftFace u v) u = Q (leftFace v u) u ∧ Q (leftFace u v) v = Q (leftFace v u) v

/-- The margin used by the general core. -/
@[expose] noncomputable def μL : ℝ := (1 / 2) ^ 34400

/-- A linearly placed cell in normal form: footprint `P' = A'·Pc + tZ·w` with `A'` upper
triangular `[[a11, a12], [0, a22]]` close to the identity, a tiny shear `w`, height scale `τ`. -/
structure LinCell where
  a11 : ℝ
  a12 : ℝ
  a22 : ℝ
  w : ℂ
  τ : ℝ
  ha11 : |a11 - 1| ≤ (1 / 2) ^ 78
  ha12 : |a12| ≤ (1 / 2) ^ 78
  ha22 : |a22 - 1| ≤ (1 / 2) ^ 78
  hw : ‖w‖ ≤ (1 / 2) ^ 65530
  hτ0 : 0 < τ
  hτ : τ ≤ (1 / 2) ^ 65530

/-- The linear part of the footprint map. -/
@[expose] noncomputable def LinCell.amap (C : LinCell) (p : ℂ) : ℂ :=
  ⟨C.a11 * p.re + C.a12 * p.im, C.a22 * p.im⟩

/-- Footprint of row `i`. -/
@[expose] noncomputable def LinCell.P (C : LinCell) (i : ℕ) : ℂ :=
  C.amap (Pc i) + (((tZ i : ℚ) : ℝ) : ℂ) * C.w

end Lin
end AllAxes
end FlatDurer
