# Bi-Lipschitz extension from Delone sets

**Arseniy Akopyan · v0.3.0 · Lean 4 formalization**

[Statement](Challenge.lean) · [Proof PDF](docs/bi-Lipschitz-extension-manuscript-v0.1.0.pdf) · [Manuscript source](docs/Manuscript.md) · [Lean implementation plan](docs/Implementation.md) · [Phase-two proof and build record](docs/Phase2.md) · [Phase-one build record](docs/Build.md)

The English manuscript and the complete Lean proof are included. [Solution.lean](Solution.lean) proves exactly the statement in [Challenge.lean](Challenge.lean).

## The result

Fix a dimension $n\ge2$, a distortion bound $H\ge1$ and $D>0$. A single constant $C(n,H,D)$ works for every $r$-separated, $R$-dense subset $S$ of Euclidean $n$-space with $R/r\le D$. Every $H$-bi-Lipschitz map from $S$ to that space admits a $C$-bi-Lipschitz homeomorphism of the entire space onto itself that agrees with the map on $S$.

The declaration **BiLipschitzExtension.extension** uses ordinary Euclidean distance. The hypotheses spell out separation and covering independently. Both Lipschitz inequalities are written without division by the distortion constant. The type of the output ensures surjectivity. The image of the input map is unrestricted. Bounding the ratio by D gives the same uniformity as using D as the ratio itself, since a covering radius may always be increased to Dr.

Separation alone fails. In widely spaced clusters one can interchange samples on concentric spheres of radii T and 2T with distortion at most two. As T grows, the image of the outer sphere under any fixed-Lipschitz extension must stay close to the inner sphere. The inverse image of an outward ray starting at the image of an inner sample then contradicts the intermediate value theorem. Section 1 gives the precise construction. This observation is not a second Lean target.

## Mathematical context

* Anton Petrunin, [PIGTIKAL, chapter 5, pp. 93–94](https://amathr.org/wp-content/uploads/2025/01/Petrunin_AMRResMonograghs2Ed2Pr.pdf#page=96), explains compact local models for Euclidean quasi-isometries and indicates a topological gluing argument, invoking Sullivan for the bi-Lipschitz conclusion.
* Michael Dymond and Vojtěch Kaluža, [Planar bilipschitz extension from separated nets](https://londmathsoc.onlinelibrary.wiley.com/doi/10.1112/jlms.70540), *Journal of the London Mathematical Society* 113 (2026), e70540, prove the planar theorem with polynomial bounds. Their companion article [Extending bilipschitz mappings between separated nets](https://doi.org/10.54330/afm.181562), *Annales Fennici Mathematici* 51 (2026), 237–260, [Theorem 1.1](https://research-explorer.ista.ac.at/download/21766/21772/2026_AnnalesFenniciMath_Dymond.pdf#page=3), relates the general extension problem to the integer lattice.
* Nina Lebedeva, [Compactness and bi-Lipschitz stability of Alexandrov spaces, v1, §14](https://arxiv.org/html/2612.29362v1#S14), gives the all-dimensional theorem with a polynomial estimate in Theorem 14.1. Theorem 14.2 and Lemma 14.3 separate approximation of a coarse map from matching two systems of points. The present target asks only for uniform finite distortion. It makes no claim about the polynomial rate or any result for Alexandrov spaces.
* Pekka Tukia and Jussi Väisälä, [Lipschitz and quasiconformal approximation and extension, §3](https://www.acadsci.fi/mathematica/Vol06/vol06pp303-342.pdf), provide the deformation machinery underlying that local correction. The manuscript uses the shrinking-scale idea and works out an elementary construction in its place.

The existence statement is known. The proof implements the gluing using explicit finite operations in every dimension.

## Proof strategy

On each bounded region, a coarse map at small additive error is close to a genuine bi-Lipschitz map by compactness. To make those local choices agree, the manuscript builds a bounded smooth map regular near all faces of dyadic cubes in a half-space. It uses finitely many tangential oscillations and normal corrections. Local inverse charts lift a small displacement to the faces. Exact conjugacies of short dilations fill the tile interiors. A change of coordinates turns this lift into a correction supported in a product, fixing the required ends. Two finite inductions then glue the models. Finally, uniformly short point moves in disjoint families give exact agreement with the prescribed values.

The ball-image argument uses a port of the MIT-licensed Lean implementation of Kuhn's cubical Sperner lemma and Brouwer fixed point by harfe. The five vendored files retain the original notice and revision. The affine approximation step uses Mathlib's Rademacher theorem. [Pinned Sperner source](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c)

## Project and local checks

The project uses Lean **v4.37.1** and Mathlib **v4.37.1** at commit [58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). It is independent of other projects. Use a fresh Linux directory with Git and elan, working at the repository root. Keep the checked-in manifest.

```sh
lean --version
lake --version
lake exe cache get
lake build Challenge Solution
lake env lean Challenge.lean
python3 scripts/check.py
python3 scripts/check_signatures.py
python3 scripts/check_axioms.py
```

The expected proof-hole warning comes from the statement in Challenge. Solution imports the checked development independently. The source checks verify the frozen statement and project layout. The signature check elaborates the 29 types in the original implementation plan. The axiom audit covers the public proof declarations and the extension theorem. See the phase-two record for the verification results.

For a local Comparator diagnostic after building, use Linux with bubblewrap and run

```sh
python3 scripts/compare.py
```

This uses the toolchain's `lake comparator --config` over a temporary copy of the selected configuration with the bundled independent kernels registered, following the [official template checker](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/scripts/verify-comparator.sh). The cloud environment prevented bubblewrap from setting up the isolated comparison. The phase-two record distinguishes that unavailable check from successful local proof checks.

The repository layout follows the [Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) and [template](https://github.com/PalomarRegistry/PalomarTemplate). Review the [toolchain policy](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/toolchains.json), [rendering window](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/verso-toolchains.json) and [verification procedure](https://github.com/PalomarRegistry/PalomarSubmission) again before any future submission. Local diagnostics do not reproduce protected hosted verification.

## License

This project is licensed under the **Apache License 2.0** (see [LICENSE](LICENSE) and [NOTICE](NOTICE)). The five vendored cubical Sperner and Brouwer fixed-point files under `BiLipschitzExtension/Topology/Sperner/` are ported from [harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c) and remain under the **MIT License** with their original copyright and license headers preserved in each file.
