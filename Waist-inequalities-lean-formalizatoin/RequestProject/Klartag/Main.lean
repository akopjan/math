module

public import RequestProject.Klartag.GaussWaist
public import RequestProject.Klartag.Cube

/-!
# Klartag's waist theorems: main statements

B. Klartag, *Convex geometry and waist inequalities*, GAFA 27 (2017), arXiv:1608.04121.

* `Klartag.gaussian_waist` — **Theorem 1.1** (Gromov's Gaussian waist inequality, Klartag's
  proof): for every continuous `f : ℝⁿ → ℝˡ` (`1 ≤ ℓ ≤ n`) there is a `t` with
  `γ_n(f⁻¹(t) + rBⁿ) ≥ γ_ℓ(rB^ℓ)` for all `r > 0`.
* `Klartag.cube_waist` — **Theorem 1.4** ("waist of the cube", conjectured by Guth): for every
  continuous `f : (0,1)ⁿ → ℝˡ` there is a `t` with `Vol*_{n-ℓ}(f⁻¹(t)) ≥ 1`.
-/

@[expose] public section

namespace Klartag

open MeasureTheory Metric Set
open scoped ENNReal Pointwise

/-- **Gaussian waist inequality** (Gromov; Klartag, Theorem 1.1). -/
theorem gaussian_waist {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (f : EE n → EE ℓ)
    (hf : Continuous f) :
    ∃ t : EE ℓ, ∀ r : ℝ, 0 < r →
      gaussMeasure ℓ (closedBall 0 r) ≤ gaussMeasure n (f ⁻¹' {t} + closedBall 0 r) :=
  gaussian_waist' hℓ hℓn f hf

/-- **Waist of the cube** (Klartag, Theorem 1.4). -/
theorem cube_waist {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (f : openCube n → EE ℓ)
    (hf : Continuous f) :
    ∃ t : EE ℓ, 1 ≤ lowerMinkowski ℓ (Subtype.val '' (f ⁻¹' {t})) :=
  cube_waist_of_gaussian (fun g hg => gaussian_waist hℓ hℓn g hg) f hf

end Klartag
