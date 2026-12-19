# Akopyan–Karasev, *Waist of balls in hyperbolic and spherical spaces* (arXiv:1702.07513)

Lean files: `RequestProject/BallWaist/`.  Statements of Theorem 1.1 are in
`RequestProject/BallWaist/Statements.lean`, definitions in `RequestProject/BallWaist/Defs.lean`;
the unproved Theorems 1.2 and 6.1 are isolated in `OpenProblems.lean` at the project root
(a separate library `OpenProblems`, not built by default and imported by nothing else, so the
rest of the project is `sorry`-free).

| Result | Lean name | Status |
| --- | --- | --- |
| Theorem 1.1, spherical case | `BallWaist.waist_spherical_ball` | proved |
| Theorem 1.1, hyperbolic case | `BallWaist.waist_hyperbolic_ball` | proved |
| Theorem 1.2 (balls in `CAT(κ)` manifolds) | `BallWaist.waist_CAT_ball` | `sorry` |
| Theorem 6.1 (monotonicity of Minkowski content) | `BallWaist.minkowski_monotone` | `sorry` |

`#print axioms` for both proved theorems: `propext`, `Classical.choice`, `Quot.sound`.

## Structure of the proof of Theorem 1.1

* `Transfer.lean` — the abstract transfer argument.  Given a map `H : 𝕊ⁿ → X` onto a compact
  ball `C`, locally `(1 + o(1)) L(t)`-Lipschitz and multiplying volumes by at least `a L(t)^{n-k}`
  (`t` = distance to the base point), the localization of the proof of Gromov's waist theorem
  (`Pieces.lean`) yields a fibre with lower Minkowski content `≥ a · vol(𝕊ᵏ)`.
* Spherical case: `RadialSphere.lean` (profile `G(ρ(t)) = a G(t)`, `G = ∫ sin^{k-1}`, the key
  inequality `a ≤ κᵏ`), `SphereMap.lean`, `SphereJac.lean` (Jacobian), `SphereLip.lean`
  (local Lipschitz bound), `SphereMain.lean`.
* Hyperbolic case (Poincaré ball model): `RadialHyp.lean` (profile `Gₕ(ρ(t)) = a G(t)`,
  `Gₕ = ∫ sinh^{k-1}`, `a = Gₕ(R)/G(π)`, `a ≤ κᵏ` with `κ = sinh ρ / sin`), `HypMap.lean`
  (the map `x ↦ σ(ρ(t)) v`, `σ(r) = sinh r / (1 + cosh r)`, the hyperbolic law of cosines
  `cosh d(Hx, Hy) = cosh ρ₁ cosh ρ₂ - κ₁κ₂⟪u₁, u₂⟫`, the local Lipschitz bound), `HypJac.lean`
  (polar coordinates for the hyperbolic volume, the Jacobian bound, hyperbolic balls are
  Euclidean balls of radius `σ(R)`, `vol B_ℍᵏ(R) ≤ vol(𝕊^{k-1}) Gₕ(R)`), `HypMain.lean`.
* `TopDim.lean` — the case `k = n`.

## Why Theorems 1.2 and 6.1 are not proved

The paper proves Theorem 6.1 by isometrically embedding the manifolds into a Euclidean space
(Nash's theorem) and invoking Kneser–Poulsen-type results on volumes of unions of balls.
Theorem 1.2 follows from Theorem 6.1 using an anti-1-Lipschitz map from a model ball onto the
`CAT(κ)` ball, built from the Riemannian exponential map.  Mathlib provides none of these tools
(Nash embedding, exponential map and geodesics on Riemannian manifolds, the comparison of the
Hausdorff measure with the Riemannian volume), so these two statements are left as `sorry`.
