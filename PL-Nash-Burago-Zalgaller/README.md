# Isometric PL approximation in positive codimension

**Arseniy Akopyan** · [Lean statement](Challenge.lean) · [Project metadata](formalization.yaml)

> **Development snapshot 6 — not a completed Palomar submission.**
> The 104 machine-checked supporting theorems from snapshot 4 are unchanged.
> Snapshots 5 and 6 add 34 draft Lean theorems in seven files, without proof
> placeholders in those files. At the author's request they have not been
> elaborated, compiled, or audited in Lean. The target remains unproved;
> the new Solution.lean is an assembly module, not a Comparator solution.

Can the surface of a unit cube fit into an arbitrarily thin neighborhood of
the surface of a cube of side $1/2$, without stretching, shrinking, or
intersecting itself? [Burago and Zalgaller][bz] showed that it can.
Finitely many new creases suffice.

Now take the boundary of a **four-dimensional** cube centered at the origin.
Given $\varepsilon>0$, can we subdivide its eight cubical facets into
tetrahedra and place them rigidly in $\mathbb R^4$, keeping the pieces joined
and the whole boundary embedded, so that every point $x$ ends up within
$\varepsilon$ of $x/2$?

Only the final placement matters. We do not ask for a continuous folding
motion. This is one instance of the proposed generalization of the
Burago–Zalgaller approximation theorem.

## The statement

**Proposed theorem.** Let $X$ be a finite piecewise Euclidean simplicial
complex of dimension at most $n$, and let $N>n$. Suppose that
$f_0\colon X\to\mathbb R^N$ is a short piecewise linear (PL) immersion.
For every $\varepsilon>0$ there exists a PL immersion
$f\colon X\to\mathbb R^N$ such that

$$
\sup_{x\in X}\lVert f(x)-f_0(x)\rVert < \varepsilon
$$

and, on each simplex $\sigma$ of some finite subdivision of $X$,

$$
\lVert f(x)-f(y)\rVert=|x-y|_\sigma
\qquad(x,y\in\sigma).
$$

**If $f_0$ is an embedding, $f$ can be chosen to be an embedding.**

Here $|x-y|_\sigma$ is the Euclidean distance in the simplex. Shortness
means that the corresponding inequality $\leq$ holds on each simplex of
a subdivision on which $f_0$ is affine. The two subdivisions may differ.
Thus the error tolerance applies only to the positions of points.

An immersion is a locally injective map, including at points where several
simplices meet. To see why this matters, fold two congruent triangles sharing
an edge onto the same triangle. Each triangle retains its metric, yet every
neighborhood of an interior point of the common edge contains two distinct
points with the same image.

## From surfaces to polyhedra

In [**Theorem 1.4**][bz], Burago and Zalgaller start with a strictly short
$C^2$ immersion of a compact polyhedral surface into $\mathbb R^3$.
They obtain uniform approximation by isometric PL immersions, with the
same embedding clause as above. Their Example 1.11 is the cube.
The proposed extension starts with a PL map and allows Lipschitz constant
one. It asks for the same conclusion in every positive codimension, even
when the complex has singularities that prevent it from being a manifold.

Two other approximation results help locate the difficulty.

- [**Akopyan, Theorem 3.7**][thesis] treats arbitrary short maps of finite
  Euclidean polyhedra into $\mathbb R^N$ for $N\ge n$. The approximants
  are isometric on the pieces. They may fold one piece onto another.
  In a [2011 research proposal][proposal], Akopyan credits Svetlana Krat,
  Dmitri Burago and Anton Petrunin for the two-dimensional case and
  proposes extending the Burago–Zalgaller theorem to higher dimensions.
- [**Minemyer, Theorem 1.2**][min-preprint] also starts with an arbitrary
  short map. He obtains PL intrinsic isometric embeddings for $N\ge 3n$
  and continuous intrinsic isometric embeddings for $N\ge 2n+1$.
  Here the initial map already has the required local or global injectivity.
  Can we retain it even when $N=n+1$?

In the smooth setting [Nash][nash] proved the $C^1$ approximation theorem
in codimension at least two, and [Kuiper][kuiper1] reached codimension one.
[Gromov's rumpling theorem][gromov] allows a short map from a Riemannian
$n$-manifold to $\mathbb R^n$ to be approximated by maps preserving the
length of every curve.

[Petrunin][petrunin] used polyhedral approximation to characterize the
compact metric spaces that admit an intrinsic isometry into $\mathbb R^n$.
[Minemyer][pro] showed that each such space admits an intrinsic isometric
embedding into $\mathbb R^{2n+1}$. For a geometric introduction to the
folding constructions, see [Petrunin and Yashinski][lectures], especially
Lecture 3 and the final remarks.

## Reading the Lean statement

[PL.isometric_approximation](Challenge.lean#L66) uses the same predicate
twice. The change from short to isometric takes place inside it.

```lean
theorem isometric_approximation {n N : ℕ} (hcodim : n < N)
    (X : Polyhedron n) (f₀ : C(X, 𝔼 N))
    (hshort : X.PiecewiseAffine (LipschitzWith 1) f₀)
    (himm : IsLocallyInjective f₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(X, 𝔼 N), ‖f - f₀‖ < ε ∧
      X.PiecewiseAffine Isometry f ∧
      IsLocallyInjective f ∧
      (IsEmbedding f₀ → IsEmbedding f) := by
  sorry
```

`Polyhedron n` uses a [Mathlib simplicial complex][complex] to specify the
topology and the gluing. Each face has its own affine chart into
$\mathbb R^n$, and the charts induce identical distances on overlaps.
The dimension of the auxiliary realization plays no role in the inequality
$n<N$.

`PiecewiseAffine` quantifies over a finite subdivision and an affine map
on each piece in these coordinates. On lower-dimensional pieces, a short
affine map extends by orthogonal projection onto the affine span. An
isometric one extends by completing orthonormal frames. This explains why
the Lean predicate can use maps defined on all of $\mathbb R^n$.

## Formalization status

The statement and the supporting results typecheck with Lean and Mathlib
v4.37.0. The single `sorry` in `Challenge.lean` is intentional and marks
the challenge target. The separate module `Partial.lean` repeats the
definitions independently, rather than importing the admitted theorem.

| Verified declarations in `Partial.lean` | Contribution |
|---|---|
| `cross_energy`, `join_secant_identity` | Exact squared-distance identities for weighted joins |
| `join_short`, `join_defect_lower_bound`, `strict_join_exterior_unique` | Shortness and uniqueness of the exterior point under strict shortness |
| `null_coordinate_identity`, `partial_join_defect`, `radial_contact_identity`, `comparison_bound` | Auxiliary quadratic identities and scalar estimate |
| `approximation_of_piecewise_isometry` | The already piecewise isometric case |
| `isometric_approximation_dim_zero` | The full zero-dimensional case |
| `Polyhedron.scale_short`, `reduce_to_strict_short` | Reduction of the general statement to the strictly short case, conditional on a proof of that case |

The new module `Correction.lean` formalizes the metric portion of the
one-point and finite-mark correction in Section 3 of the
[reviewed manuscript](PL-joint-reviewed.pdf).

| Verified declarations | Contribution |
|---|---|
| `segment_join_short`, `correctionGraph_short`, `correctionGraphOn_short` | A single-valued, short correction graph |
| `correction_ray_contact`, `correction_ray_contact_on`, `compact_convex_ray_exit` | Existence of contact and boundary exit on rays |
| `one_point_correction`, `one_point_correction_on`, `one_point_correction_convex` | Existence of the metric correction, including on compact convex domains |
| `correction_ray_exact`, `exact_contact_cone`, `correction_cone_isometric_on` | Metric exactness of contact cones |
| `correction_ray_nonviolating`, `correction_violation_radius` | Radial monotonicity and isotropic localization |
| `finite_mark_correction`, `rigid_barycenter` | Finite marked values, agreement on convex combinations |
| `correction_finite_isometric_cover`, `finite_mark_correction_isometric_cover` | Preservation of a finite cover by metric-exact pieces |
| `affine_contact_defect` | Linear cutting of affine isometric pieces by contact equations |

### Quantitative folding and separation

The two new modules focus on Lemma 1 and Sections 8–12, rather than
developing the metric correction procedure further.

| Verified declarations | Contribution |
|---|---|
| `foldP_interpolate`, `foldStep_interpolate`, `fold_interpolate` | Convex labelled cells and affine interpolation for the recursive wave (8) |
| `foldStep_energy`, `fold_null_secant` | Exact null-coordinate secant identity, in every dimension and on every common labelled cell |
| `continuous_foldP`, `continuous_foldStep`, `continuous_foldZ`, `continuous_foldV` | Continuity across the branches and periods |
| `foldPhase_bounds`, `foldP_bounds`, `foldStep_bounds`, `foldZ_bounds`, `foldV_bounds` | Quantitative amplitudes: $|z_i|\le4h$ and $|v_i-u_i/2|\le8h$ |
| `finite_foldLabel` | Finitely many period/branch labels at each stage on bounded inputs |
| `mixed_defect`, `shortened_defect` | Absorption of the mixed term in (48) and the constant $1/8$ in (49), assuming the stated variance and inner-product estimates |
| `orthogonal_secant_lower`, `meridional_secant_lower` | The separation estimate (60), with the larger of the two radii |
| `meridional_derivative_lower` | (59) implies (60) on convex sets when the partial derivatives exist throughout |
| `meridional_eq_of_image_eq` | Equal images imply equal meridional coordinates, and equal independent heights at positive radius |
| `chain_secant_error`, `chain_injective_bound` | Summing secant errors across finitely many pieces and separation when the common leading map is an isometric inclusion |
| `compact_injective_perturbation` | Global embedding reduction: small uniform perturbations only need to separate pairs within a fixed distance |

### Contact derivatives, triangular slope matrices and generic choice

The latest three modules formalize the linear-algebraic portion of Lemma 1
and the normalized contact derivative estimates of §4.

| Module | Verified contribution |
|---|---|
| [Contact.lean](Contact.lean) (22 theorems) | Coercivity and inverse estimates, skew resolvent identity, compactness of the limit-resolvent space, invertibility and skew part on the orthogonal complement of the kernel, exact contact quadratic identity, normalized inverse bound, elimination (23), and both estimates (24) under the indicated contact and metric hypotheses |
| [Slope.lean](Slope.lean) (17 theorems) | Nonzero ordered row minor, invertible masked triangular compression, nonzero determinant polynomial (12), simultaneous choices for branch substitutions $a_i$ or $2/a_i$, reduction of (11) for split limit-resolvents, nonvanishing for those split matrices, and finite uniform choices with a positive determinant-product reserve on compact polynomial families |
| [WaveSlope.lean](WaveSlope.lean) (7 theorems) | Exact branch secants of (8), expression of the recursive normal coordinates in terms of linear coefficients, lower triangularity and diagonal $1/2$ of the normalized matrix, and the secant identity corresponding to $2B=RB_0R$ |

The nonzero determinant argument is proved by selecting an invertible
row minor, masking the other rows, and rescaling the invertible compression.
It avoids a multivariate coefficient extraction. The skew-resolvent limit
is handled in coordinate-free form by the identity
$\langle x,Cx\rangle=\|Cx\|^2$ and the restriction to the orthogonal complement
of the kernel.

**Remaining gaps.** These modules do not yet constitute a proof of Lemma 1
or §§8–12 as a whole. The compactness and split-matrix lemmas still need to
be assembled via orthonormal changes of coordinates to obtain the full
uniform inverse estimate (6) for the actual folds. The estimates (7), (10)
and their connection with simultaneous corrections (13), the physical
coordinate graph, gluing/triangulation, and the geometric localization and
compatible contact sets leading to (59) remain to be formalized. The
separation theorem (60) is conditional on (59); the finite-chain lemma is
not a proof that the constructed segments admit the needed partitions.
The averaging and probability estimates leading to (48) are likewise
still assumptions of the algebraic estimate (49).

The [axiom audit](AXIOMS.txt) reports only standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound` for the 104 checked theorems.
No additional mathematical axiom, `sorryAx`, or unproved lemma occurs in
their proofs. The mathematical draft is not independently certified.

## Snapshot 5: joining and globalization

The following source files are new. Their proofs are written out, but their
elaboration and axiom dependencies have not been checked.

| File | Draft theorems | Mathematical content |
|---|---:|---|
| [JoinGeometry.lean](JoinGeometry.lean) | 11 | Support-aware barycentric secant identity; actual marked joins; exterior uniqueness, hyperplane weight uniqueness; zero-weight boundary identification; single-valued short map on the represented domain |
| [JoinCompact.lean](JoinCompact.lean) | 5 | Closed equations for the changing active lists, compactness of the witness space and its source projection, reconstruction of a join |
| [Globalization.lean](Globalization.lean) | 5 | Quantitative lower bound and surjectivity for a small Lipschitz graph perturbation of the identity; common-cover radius; global embedding criterion |
| [Solution.lean](Solution.lean) | 1 | Final implication from the existence of piecewise-isometric approximants injective on a common open cover to the full desired approximation conclusion |

## Snapshot 6: preparation, mixing and secant separation

These 12 further draft theorems require no new mathematical axioms or
proof placeholders, but have not been checked in Lean.

- [Preparation.lean](Preparation.lean) (3): the orthogonal-projection
  version of (35), positivity, vanishing on contact directions, and the
  upper and lower bounds on the residual metric.
- [MixedGeometry.lean](MixedGeometry.lean) (6): the geometric quadratic
  contact-defect estimate (42) for a short map, solution of the scalar
  inequality in (43), upper strip margin (44), and contact complementarity
  for changing finite lists.
- [SecantGeometry.lean](SecantGeometry.lean) (3): defect polarization and
  the exact normalized separation estimate (32), with coefficient 161/480,
  including its contradiction with complementary slackness.

These are local geometric implications. They do not establish the uniform
estimates for the actual rapidly varying maps, the existence of their
compatible contact lists, or the asymptotic error absorption in §12.
The full skeleton induction and Comparator theorem remain unfinished.

The proof of the main theorem still requires construction of the approximants,
not merely their assembly. In particular:

1. §§2–3: produce the required compatible finite polyhedral subdivisions from
   the metric-isometric covers, assemble the flat folding in the actual source
   and target coordinates, and establish its full uniform inverse estimate.
2. §§4–5: establish openness/coverage of the represented domain for the
   actual exterior data, including relative-face compatibility. Compactness
   and well-definedness are not substitutes for existence.
3. §§7–11: construct the simultaneous contact lists, smooth/PL perturbations,
   and finite partitions, with the uniform control required by the manuscript.
4. §12: prove injectivity of those constructed maps on a common open cover
   (including points on distinct incident faces), deriving the needed
   secant and meridional estimates from the construction.
5. §13: perform the skeleton induction and obtain the piecewise-affine
   witness in the precise Mathlib definition.

The [Comparator configuration](comparator.json) and Challenge.lean are
unchanged. Solution.lean intentionally does not declare PL.isometric_approximation:
doing so would require the unfinished construction. The hypothesis
hconstruct in approximation_of_common_cover is explicit and has not been
proved. There is no passing Comparator verdict.

### Reproduce the local checks

With an installed [Lean toolchain manager](https://github.com/leanprover/elan),
from the project directory:

```sh
lake update
lake exe cache get
lake build Correction WaveSlope
lake env lean Audit.lean
lake env lean Challenge.lean
```

The last command produces one expected placeholder warning; the partial build
and audit were verified in snapshot 4. These commands were not rerun in
snapshots 5 or 6. The original seven supporting modules were previously tested
against Mathlib v4.37.0. To check the new draft, separately run
`lake build Solution` when testing is authorized; no successful result
is claimed.

OpenAI Codex assisted with the research draft, the Lean definitions,
supporting formal proofs and the documentation.

## References

1. Yu. D. Burago and V. A. Zalgaller,
   [*Isometric piecewise linear immersions of two-dimensional manifolds with polyhedral metrics into $\mathbb R^3$*][bz].
   Algebra i Analiz **7** (1995), no. 3, 76–95.
   English translation, St. Petersburg Math. J. **7** (1996), 369–385.
   See §§1.2–1.4 and 1.10–1.11.
2. A. V. Akopyan, [*Discrete Transversals of Convex Sets*][thesis].
   Candidate of Sciences dissertation, Moscow, 2010, in Russian.
   Chapter 3, *A PL analogue of the Nash–Kuiper theorem*, Theorem 3.7.
   [Thesis reader][reader] · [Dissertation abstract][abstract] · [2011 research proposal][proposal].
3. B. Minemyer, [*Isometric embeddings of polyhedra into Euclidean space*][min].
   J. Topol. Anal. **7** (2015), 677–692.
   [Theorem 1.2 in the preprint][min-preprint].
4. J. Nash, [*$C^1$ isometric imbeddings*][nash].
   Ann. of Math. (2) **60** (1954), 383–396.
5. N. H. Kuiper, *On $C^1$-isometric imbeddings*,
   [I][kuiper1] and [II][kuiper2].
   Proc. K. Ned. Akad. Wet. Ser. A **58** (1955), 545–556 and 683–689.
6. M. Gromov, [*Partial Differential Relations*][gromov].
   Ergebnisse der Mathematik und ihrer Grenzgebiete (3), vol. 9, Springer, 1986, §2.4.11.
7. A. Petrunin, [*On intrinsic isometries to Euclidean space*][petrunin].
   St. Petersburg Math. J. **22** (2011), 803–812.
   [Preprint][petrunin-preprint], Theorems 1.3 and 1.5.
8. A. Petrunin and A. Yashinski, [*Piecewise distance preserving maps*][py].
   St. Petersburg Math. J. **27** (2016), 155–175.
   [Expanded lecture notes][lectures], Lectures 3–4 and Theorem 5.4.
9. B. Minemyer, [*Isometric embeddings of pro-Euclidean spaces*][pro].
   Anal. Geom. Metr. Spaces **3** (2015), 317–324.
   [Theorem 1.3 in the preprint][pro-preprint].

[bz]: https://www.mathnet.ru/eng/aa555
[thesis]: https://search.rsl.ru/ru/record/01004895074
[reader]: https://dlib.rsl.ru/viewer/01004895074
[abstract]: https://search.rsl.ru/ru/record/01004615038
[proposal]: https://old.mccme.ru/dfc/2011/Program2/Akopyan_Summary.pdf
[min]: https://doi.org/10.1142/S179352531550020X
[min-preprint]: https://arxiv.org/pdf/1211.0586#page=2
[nash]: https://doi.org/10.2307/1969840
[kuiper1]: https://doi.org/10.1016/S1385-7258(55)50075-8
[kuiper2]: https://doi.org/10.1016/S1385-7258(55)50093-X
[gromov]: https://doi.org/10.1007/978-3-662-02267-2
[petrunin]: https://doi.org/10.1090/S1061-0022-2011-01169-0
[petrunin-preprint]: https://arxiv.org/abs/1003.5621
[py]: https://doi.org/10.1090/spmj/1381
[lectures]: https://arxiv.org/abs/1405.6606
[pro]: https://doi.org/10.1515/agms-2015-0019
[pro-preprint]: https://arxiv.org/abs/1312.0145
[complex]: https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Convex/SimplicialComplex/Basic.html#Geometry.SimplicialComplex
