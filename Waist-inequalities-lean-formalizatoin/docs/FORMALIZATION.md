# Formalization: Y. Memarian, "On Gromov's Waist of the Sphere Theorem" (arXiv:0911.3972)

The mathematical source was retrieved from the arXiv LaTeX source. All code resides in `RequestProject/Waist/`, with the aggregating module at `RequestProject/Waist.lean`. Build target: `lake build`.

## Overview of Formalized Results

| Paper Statement | Lean Declaration | Status |
|---|---|---|
| Theorem 1.1 (Gromov's waist theorem for the sphere) | `Waist.gromov_waist` (`Main.lean`) | The case $1 < k < n$ is deduced via Klartag's spherical partition scheme; the topological step (`klartag_partition_sphere`, via tree Borsuk–Ulam `tree_borsuk_ulam`) is **proved**; centers are selected following Klartag (§4) with $\sin$-concavity in place of log-concavity; the key lemma `sphereMeasure_inter_tube_quasiconcave` (`CenterSelection.lean`) is **proved** (`HemisphereCase.lean`, `CapQuasiconcave.lean`); theorem **fully proved**. |
| Theorem 1.1 for $k = 0$ | `Waist.gromov_waist_zero` (`BorsukUlam.lean`) | **Proved** |
| Theorem 1.1 for $k = 1$ (via median and Lévy's isoperimetric inequality) | `Waist.gromov_waist_one` (`WaistOne.lean`) | **Proved** |
| Theorem 1.1 for $k \le 1$ or $k = n$; in particular for $\mathbb{S}^1$ and $\mathbb{S}^2$ ($k \le n \le 2$) | `Waist.gromov_waist_of_le_one_or_eq`, `Waist.gromov_waist_of_le_two` (`Main.lean`) | **Proved** |
| Lévy's isoperimetric inequality on the sphere (half-volume case: if $\operatorname{vol} A \ge \operatorname{vol} \text{hemisphere}$, then $\operatorname{vol}(A+\varepsilon) \ge \operatorname{vol}(\text{hemisphere}+\varepsilon)$) | `Waist.levy_hemi` (`Levy.lean`, two-point symmetrization) | **Proved** |
| Theorem 1.1 for $k = n$ (via Borsuk–Ulam and rotational invariance of measure) | `Waist.gromov_waist_top` | **Proved** |
| Theorem 1.1, "for each $\varepsilon$" variant obtained at the end of the paper | `Waist.gromov_waist_eps` | Deduced from `gromov_waist` |
| Theorem 2 (Borsuk–Ulam) | `Waist.borsuk_ulam`, `Waist.borsuk_ulam'` | **Proved** (`Waist.borsuk_ulam_sph` in `Waist/BorsukUlamTucker.lean`, derived from a Tucker-type lemma `Waist.Tucker.exists_zero_of_equivariant` without external libraries) |
| Invariance of `sphereMeasure` under linear isometries | `Waist.sphereMeasure_preimage_rot` | **Proved** |
| Theorem 2 for $k \le 1$ | `Waist.borsuk_ulam_of_le_one` | **Proved** |
| Section 2 remark: for $k = n$, $\varepsilon \ge \pi/2$, the waist inequality follows from Borsuk–Ulam | `Waist.waist_of_antipodal`, `Waist.waist_top_dim` | **Proved** |
| Waist inequality for $\mathbb{S}^1 \to \mathbb{R}$, $\varepsilon \ge \pi/2$ | `Waist.waist_circle` | **Proved** |
| Theorem 3 (Gromov–Borsuk–Ulam) as stated in the paper ($k \le n$) | `Waist.not_gromov_borsuk_ulam` (`Counterexample.lean`) | **Refuted**: explicit counterexample for $n = k = 1$, $i = 2$ |
| Theorem 4 (pancake partitions) as stated in the paper ($k \le n$) | `Waist.not_pancake_partition` | **Refuted** (same counterexample) |
| Theorem 3 with corrected condition $k < n$ | `Waist.gromov_borsuk_ulam` (`Main.lean`) | **Proved** (from tree Borsuk–Ulam `tree_borsuk_ulam` via `Waist.gromov_borsuk_ulam_of_tree`, `GBUReduction.lean`) |
| Reduction of Theorem 3 to tree Borsuk–Ulam; continuity of pieces in Hausdorff metric | `Waist.gromov_borsuk_ulam_of_tree`, `Waist.eventually_hausdorffDist_piece_lt`, `Waist.continuousAt_center_piece` (`GBUReduction.lean`) | **Proved** |
| Local estimate for thin convex pieces of the sphere ($\delta$-pancake near a $k$-dimensional great sphere) | `Waist.thin_piece_local_estimate` (`ThinPiece.lean`) | **Proved** |
| Analytic step without continuity: every sufficiently thin pancake has a center satisfying the waist estimate up to error $\varepsilon$ | `Waist.thin_pancake_centers` (`ThinCenters.lean`) | **Proved** |
| Theorem 4 with $k < n$ in codimension one ($n = k + 1$) | `Waist.pancake_partition_codim_one` (`PancakeCodimOne.lean`) | **Proved** |
| Convex (cone) sets of small volume are spherical $(n-1, \delta)$-pancakes; transition from spherical pancakes to pancakes in the paper's sense (`IsPancake`) | `Waist.exists_measure_lower_bound_of_spread`, `Waist.sphPancake_of_measure_lt`, `Waist.isPancake_of_sphPancake` (`PancakeCodimOne.lean`) | **Proved** |
| Theorem 3 for $i \le 1$ (single pair of hemispheres) | `Waist.gromov_borsuk_ulam_le_one` (`GBUOneStep.lean`) | **Proved** |
| Theorem 3 for a single level with normal constrained to a $(k+1)$-subspace | `Waist.gromov_borsuk_ulam_one_constrained` | **Proved** |
| Hemispheres depend Lipschitz-continuously on their pole in the Hausdorff metric | `Waist.hausdorffDist_hemi_le` | **Proved** |
| Theorem 1.1 for all $\varepsilon \ge \pi/2$ and all $k \le n$ (a single point $z$ for all such $\varepsilon$) | `Waist.gromov_waist_of_pi_div_two_le` | **Proved** |
| Pieces avoid levels: if at each level all cuts contain $L_j$, then pieces do not intersect any $L_j$ | `Waist.piece_avoids_levels` (`Localization.lean`) | **Proved** |
| Assembly of local estimates into the global waist inequality (equal piece volumes not required) | `Waist.measure_le_tube_of_local` | **Proved** |
| Spherical analogue of Klartag Proposition 3.2 (pancake net) | `Waist.klartag_pancake_net` (`PancakeNet.lean`) | **Proved** |
| Spherical analogue of Klartag Proposition 4.2 (waist with error $\varepsilon$) | `Waist.waist_approx_sphere` (`KlartagWaist.lean`) | **Proved** from `klartag_centers_sphere` |
| Continuous center selection (§4 of Klartag on the sphere) | `Waist.klartag_centers_sphere` (`CenterSelection.lean`) | **Proved** together with the key lemma `sphereMeasure_inter_tube_quasiconcave` |
| Limit $\varepsilon \to 0$ | `Waist.waist_of_waist_approx` | **Proved** |
| Derivation of spherical Klartag Theorem 3.1 from tree Borsuk–Ulam (Klartag Theorem 2.1) | `Waist.klartag_partition_of_tree_borsuk_ulam` (`TreeBorsukUlam.lean`) | **Proved** |
| Tree Borsuk–Ulam theorem | `Waist.tree_borsuk_ulam` | **Proved** for arbitrary depth (Tucker-type combinatorial lemma `Waist.Tucker.exists_complementary`, `TuckerTree.lean`; continuous version `Waist.Tucker.exists_zero_of_equivariant`, `TuckerContinuous.lean`) |
| Multidimensional local estimate (model analytic step): for a closed convex cone $C \subseteq \mathbb{R}^{k+1}$ and non-negative concave 1-homogeneous $\psi$ maximized at $c$ on the unit sphere, $\psi^m dx$ gives angular cap of radius $r$ fraction at least $\operatorname{capFraction} m k r$ | `Waist.local_estimate_cone` (`LocalEstimate.lean`) | **Proved** |
| Polar coordinates around a point on the sphere, double polar coordinates for $\mathbb{R}^{n+1} = \mathbb{R}^{n-k+1} \times \mathbb{R}^k$ | `Waist.lintegral_polar_head` (`LocalEstimate.lean`), `Waist.lintegral_double_polar` (`WaistProfile.lean`) | **Proved** |
| Waist profile: $\operatorname{vol}(\mathbb{S}^{n-k} + r) = \operatorname{capFraction} (n-k) k r \cdot \operatorname{vol}(\mathbb{S}^n)$ for $0 < k \le n$, $r \ge 0$ | `Waist.sphereMeasure_tube_equator` (`WaistProfile.lean`) | **Proved** |
| Prékopa–Leindler on $\mathbb{R}$ and $\mathbb{R}^n$; Brunn–Minkowski inequality | `Waist.prekopa_leindler_one`, `Waist.prekopa_leindler_pi`, `Waist.brunn_minkowski_mul_pi` (`BrunnMinkowski.lean`), `Waist.brunn_minkowski_pi` (`Brunn.lean`) | **Proved** |
| Brunn's concavity principle: for a convex cone $K \subseteq V \times \mathbb{R}^b$, $x \mapsto \operatorname{vol}(K_x)^{1/b}$ is concave and 1-homogeneous | `Waist.brunn_concaveOn_cone` (`Brunn.lean`) | **Proved** |
| Local estimate for convex cones $K \subseteq \mathbb{R}^{k+1} \times \mathbb{R}^b$: volume fraction over cap of radius $r$ around maximum section direction is at least $\operatorname{capFraction} b k r$ | `Waist.local_estimate_convex_cone` (`ConeLocalEstimate.lean`) | **Proved** |
| Section 2.3: partition space $P_i$ and its pieces | `Waist.PartitionSpace`, `Waist.piece` (`Partitions.lean`) | Definitions |
| Pieces are open, pairwise disjoint, spherically convex, and partition the full measure | `isOpen_piece`, `disjoint_piece`, `sphConvex_piece`, `sum_sphereMeasure_piece` | **Proved** |
| Section 2.5: $|\operatorname{Aut}(T_i)| = 2^{2^i - 1}$ | `Waist.card_treeAut` (`TreeAut.lean`) | **Proved** |
| Wreath product consequence $\operatorname{Aut}(T_{i+1}) = \operatorname{Aut}(T_i) \wr \mathbb{Z}_2$ on cardinality | `Waist.card_treeAut_succ` | **Proved** |
| Section 4: definitions of $\sin$- and $\sin^\kappa$-concavity | `SinConcaveOn`, `SinPowConcaveOn` (`SinConcave.lean`) | Definitions |
| Example: $\sin$ is $\sin$-concave | `sinConcaveOn_sin` | **Proved** |
| Lemma `minima` (uniqueness of maximum; absence of local minima) | `SinPowConcaveOn.eq_of_isMax`, `SinPowConcaveOn.eq_zero_of_isLocalMin` | **Proved** (corrected formulation) |
| Lemma `raccord` (gluing concave functions) | `concaveOn_Icc_of_glue` | **Proved** |
| Lemma `compa` (comparison with $c \cos^\kappa$, and $\tau \le \pi/2$) | `SinPowConcaveOn.compa`, `SinPowConcaveOn.le_pi_div_two` (`IntegralEstimate.lean`) | **Proved** |
| Lemma `imp` (integral estimate) | `SinPowConcaveOn.imp`, `SinPowConcaveOn.imp_mul` | **Proved** |
| End of Section 6: reduction from smooth to continuous maps | `exists_fiber_of_thick_fibers`, `exists_fiber_of_uniform_approx` (`Approximation.lean`), `exists_smooth_near`, `exists_fiber_of_smooth` (`Smooth.lean`), `Waist.waist_of_waist_smooth` | **Proved** |
| Center for a fixed subspace: unique maximum on unit sphere | `Waist.concave_homog_le_mul_inner`, `Waist.inner_ge_of_near_max`, `Waist.eq_of_max_of_max` (`CenterUniqueness.lean`) | **Proved** |

All proved results have been checked with `#print axioms` and depend strictly on `propext`, `Classical.choice`, and `Quot.sound`. The library contains no `sorry`.

## Mathematical Conventions

* $\mathbb{S}^n$ is the unit sphere in $\mathbb{R}^{n+1} = \operatorname{EuclideanSpace} \mathbb{R} (\operatorname{Fin}(n+1))$.
* Measure on the sphere (`sphereMeasure`) is defined via the cone construction from §4.1:
  $\sigma(H) = (n+1) \cdot \operatorname{Leb}(\operatorname{cone}(H))$ (`Measure.toSphere` in Mathlib).
* `geoDist` denotes angular/geodesic distance; `tube A ε` denotes the closed $\varepsilon$-neighborhood $A + \varepsilon$; `equator n k` denotes the equatorial $(n-k)$-sphere where the last $k$ coordinates vanish.
* Nodes of the binary tree $T_i$ are represented as lists of booleans (paths from the root). A point $p \in P_i$ assigns a unit normal vector to each internal node. The piece corresponding to a leaf $w$ is the intersection of open hemispheres along the path to $w$.
* A pancake $(k, \varepsilon)$ (`IsPancake`) is a subset contained within the $\varepsilon$-neighborhood of a convex set of dimension at most $k$.

## Notes on the Literature Discovered During Formalization

1. **Lemma `minima` fails for the zero function:** The zero function is $\sin^k$-concave, yet every point is both a maximum and a local minimum. The formalized versions state: the maximum is unique provided the function is not identically zero (on an interval of length $< \pi$); at any interior local minimum, the function vanishes.
2. In the last line of the proof of lemma `imp`, the denominator on the right-hand side is written as $\int_\varepsilon^{\pi/2}$; the correct bound is $\int_0^{\pi/2}$, which matches the lemma statement.
3. The proof of lemma `compa` in the formalization avoids 2-dimensional homogeneous extensions: it is derived directly from the spherical chord inequality
   $$g(t) \sin(t_2 - t_1) \ge g(t_1) \sin(t_2 - t) + g(t_2) \sin(t - t_1)$$
   (`SinConcaveOn.chord`) and taking limits as $t \to 0^+$.
4. Theorem 1.1 is stated in the paper with a single point $z$ valid for all $\varepsilon > 0$, but the proof in §6 fixes $\varepsilon$ first and produces a point depending on $\varepsilon$. The formalization establishes both the uniform statement `Waist.gromov_waist` and the scale-dependent version `Waist.gromov_waist_eps`.
5. **Theorems 3 and 4 fail when $k = n$:** The paper states them for $k \le n$. An explicit counterexample (`Counterexample.lean`) shows that for $n = k = 1$, $f(x) = x_1$, no partition into 4 equal arcs can place all piece centers in a single fiber of $f$. Counting degrees of freedom reveals $n$ cut parameters against $1 + k$ conditions, necessitating $k < n$. The statements in `Main.lean` are corrected to $k < n$.

## Pancake Partitions and Dimension Counting

In Memarian's proof of Theorem 4 (§3):
1. For each level $j$ of the tree, an $(n-k-1)$-plane $L_j$ is selected, and all hyperplanes of level $j$ contain $L_j$. The open piece lies on one side of each cut, avoiding all $L_j$ (`Waist.piece_avoids_levels` in `Localization.lean`, following Klartag arXiv:1608.04121).
2. The dimension counting in lemma `knet` in the paper has an obstruction: an $(n-k-1)$-plane and a $(k+2)$-subspace in $\mathbb{R}^{n+1}$ in general position intersect only at the origin. Consequently, a net of $(n-k-2)$-spheres can only trap $(k+2)$-balls, producing $(k+1)$-pancakes rather than $k$-pancakes.
3. Following Klartag (§3), the equal-volume condition can be discarded: summing the local estimates over all pieces whose centers share the same fiber $f^{-1}(z)$ already yields $\operatorname{vol}(f^{-1}(z) + \varepsilon) \ge \rho \cdot \operatorname{vol}(\mathbb{S}^n)$ (`Waist.measure_le_tube_of_local`). The freed degree of freedom allows taking $L_j$ of dimension $n-k$, giving $k$ parameters for $k$ conditions, resolving the dimension issue.
4. The key lemma on center selection `sphereMeasure_inter_tube_quasiconcave` is established in `CenterSelection.lean`, `HemisphereCase.lean`, and `CapQuasiconcave.lean`.
