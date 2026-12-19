# Lower Bound on the Unnormalized Hausdorff Measure of a Fiber (Flat Measure on a Convex Body)

Headline theorem (`RequestProject/Klartag/FlatHausdorff.lean`), stated for Mathlib's unnormalized Hausdorff measure `μH[d]` (defined via $\sum (\mathrm{ediam}\, S_i)^d$ without the unit-ball normalization factor $\omega_d / 2^d$):

```lean
theorem Klartag.hausdorffMeasure_fiber_lower_bound {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n)
    {K : Set (EE n)} (hKc : IsCompact K) (hKv : Convex ℝ K) (hKi : (interior K).Nonempty) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ f : EE n → EE ℓ, ContinuousOn f K →
      ∃ y : EE ℓ, c ≤ μH[((n - ℓ : ℕ) : ℝ)] (K ∩ f ⁻¹' {y})
```

Explicit quantitative version: `hausdorffMeasure_fiber_ge` with constant `fiberConst n ℓ K`:

\[
c(n,\ell,K)=\frac{\mathrm{vol}(K)}{12\cdot 4^{n}\,(\mathrm{diam}K+1)^{\ell}\,\mathrm{vol}(B^n)}.
\]

Checking `#print axioms` verifies that it depends only on `propext`, `Classical.choice`, and `Quot.sound`.

*The unnormalized Hausdorff-measure bounds on fibers for continuous maps via atomic center measures, discrete Frostman inequalities, and Prokhorov compactness are obtained via Akopyan's modification of Klartag's argument.*

## 1. Where Localization Separates from the Neighborhood Estimate

This transition occurs in `Klartag.prop42` (`Klartag/Prop42.lean`):

```lean
  obtain ⟨p, hpV, z, hz⟩ := klartag_partition_sphere V hV J hJ   -- end of localization
  refine ⟨z, fun r hr => ?_⟩
  set F := f ⁻¹' {z} + closedBall (0 : EE n) r                   -- start of tube estimate
```

Everything above is localization: smoothing, large balls, the pancake net `euclid_pancake_net`, center selection `euclid_centers`, and the topological step `klartag_partition_sphere`. Everything below bounds the volume of the tube $f^{-1}(z) + B_r$.

In this development, `prop42` is separated at this junction:
* `prop42_pieces` — Localization without the tube estimate. Produces the value $z$, a finite family of disjoint measurable heavy pieces $T_w$ ($w \in H$), and centers $c_w$ with $f(c_w) = z$, $c_w \in \mathrm{centerSet} \varphi I \delta \varepsilon (T_w)$, and $1 \le 2\varepsilon + \sum \int_{T_w} \varphi_\delta$;
* `prop42` is then deduced from `prop42_pieces` via the tubular estimate.

## 2. Minimal Hypothesis Adjustments

Continuity of the density $\varphi$ was originally used for measurability. It was generalized as follows:

| Theorem | Previous requirement | Generalization |
|---|---|---|
| `core_center` | `Continuous φ` | `Measurable φ` |
| `convex_centerSet` | `Continuous φ` | `Measurable (supB φ δ)` |
| `euclid_centers` | `Continuous φ` | `Measurable φ`, `Measurable (supB φ δ)` |
| `prop42_pieces` | — | `Measurable φ`, `Measurable (supB φ δ)`, smoothing at $\delta$ |

## 3. Hausdorff Measure vs. Tube Limits

For the Gaussian waist, the limit $t_k \to t$ with `le_measure_add_closedBall` transfers tubular bounds to the limit. For Hausdorff measures $\mathcal{H}^{n-\ell}$, this limit argument cannot be applied directly because Hausdorff measure is not upper semicontinuous under convergence of sets.

Instead, the proof constructs an atomic measure on piece centers:
$$\nu_j = \sum_w \left(\int_{T_w} \varphi_\delta\right) \delta_{c_w}$$
(`centerMeasure`) and extracts a weak limit via Prokhorov's theorem (`isCompact_closure_of_isTightMeasureSet`), since all centers lie in a compact thickening of $K$.

## 4. Key Definitions and Lemmas

`Klartag/FlatDensity.lean`:
* `flatDens K = vol(K)⁻¹ · 𝟙_K`, `flatI ℓ D r = min(1, max(0, r/D))^ℓ / 2`;
* `measurable_flatDens`, `logConcave_flatDens`, `lintegral_flatDens`, `measurable_supB_flatDens`, `lintegral_supB_flatDens_lt_top`;
* `flatDens_smoothing` — Klartag's Lemma 4.1 for flat densities, using that the boundary of a convex body has measure zero (`Convex.addHaar_frontier`);
* `lintegral_comp_homothety`, `half_le_logConcave_homothety`, `peak_of_bdd`;
* **`peakProperty_flat`** — Peak property for the flat density with profile `flatI`.

`Klartag/FlatHausdorff.lean`:
* `centerMeasure`, `centerMeasure_apply`, `centerMeasure_eq_zero`;
* Discrete Frostman bound: `centerMeasure_closedBall_le`, `three_mul_le_frostConst`;
* `exists_fiber_measure_flat` (measure supported on fiber and Frostman-bounded);
* `measure_le_ediam_pow_of_frostman`, `smul_le_hausdorffMeasure_of_frostman`;
* `hausdorffMeasure_fiber_ge_of_bdd`, `hausdorffMeasure_fiber_ge`, `hausdorffMeasure_fiber_lower_bound`.

## 5. Technical Details and Hypotheses

1. **Center peak property:** A general center in the support only yields an $n$-th power scaling under homothety rather than the target $\ell$-th power. The center must satisfy density lower bounds; `peakProperty_flat` ensures this with profile $\mathrm{flatI} \ell D r = \frac{1}{2}\min(1, r/D)^\ell$.
2. **Discrete Frostman bounds:** On the discrete level, Frostman bounds hold on scales $r \gtrsim \varepsilon_j$; the Portmanteau theorem for open balls extends the bound to all $r \in (0, 2D]$ for the weak limit measure.
3. **Map extension:** Continuous maps $f : K \to \mathbb{R}^\ell$ are extended to $\mathbb{R}^n$ via Tietze extension (`ContinuousMap.exists_restrict_eq`) and composed with an injective bounded `squash` map to satisfy localization requirements while preserving fibers on $K$.
4. **Dimension requirements:** Requires $1 \le \ell < n$. The condition $\ell < n$ is needed for `euclid_pancake_net`. The case $\ell = 0$ is trivial (the fiber is the entire body $K$).
