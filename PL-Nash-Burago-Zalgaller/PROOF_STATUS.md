# Proof status

The Comparator target and its hypotheses are unchanged. The revised TeX manuscript is the source of truth, especially its three corrections in the review section. The proof is complete: no `sorry` is left in the dependencies of the target. The first section below is the current state; the later sections are earlier checkpoints, and their lists of remaining work are obsolete.

## C proved; no placeholder left in the proof (2026-12-23, latest)

Lemma C (§§9–12) is proved: `strip_transition` in TubeCommit.lean. In FaceStep.lean
`faceStep_mollified_strip_and_injectivity` is now a theorem, and no `sorry` is left in the
dependency closure of `PL.isometric_approximation`. AuditSolution.lean reports only
`propext`, `Classical.choice` and `Quot.sound`. The target and its hypotheses are unchanged;
the statement and all definitions it uses were compared with those of Challenge.lean term by
term. The only remaining `sorry` in the source tree is the intentional one in Challenge.lean.

### The proof of C

1. **Count of pieces (§3, §13 Step 1).** Lemma 1 now also bounds the number of affine formulas
   along exact chords from one point, by a number which depends only on the dimensions and on
   the number of active marks. For this Lemma1.lean was split into Lemma1Head, Lemma1Export and
   Lemma1. The main theorem `lemma1_flat_with_constraints` keeps its statement; the steps before
   it have an additional conclusion.
2. **Joined map near the axis (§8).** The strip map is approximated by a piecewise isometric
   map; the vertices of its exact cells in the plane of the face are the new marks. The joins
   with old and new marks give a piecewise isometric map with controlled slopes near every
   admissible point of the face.
3. **Blending (§§9–10).** Below a transition layer the new strip map is the average of the
   joined and the short map around a contracted centre; above the layer it is the smooth strip.
   Condition (27) is proved below the layer and in the part of the layer where the smooth strip
   has a small weight, and separately where it has a definite weight.
4. **Angular term (§11).** The transverse directions of the cofaces enter through a small
   angular term; its size is bounded by the margin chosen in `ConicalFaceState`.
5. **New state (§12).** In a tube around the face the new exterior maps are given by the strip
   map, outside a thinner tube they are the old ones. The joins over all unprocessed faces
   are glued to one map.
6. **Injectivity (§12).** For a sequence of steps with vanishing parameters, two different
   points with the same value cannot converge to one point: the cases are two joins of the old
   state, two joins of the tube, and one of each.

| Modules | Content |
|---|---|
| Lemma1Head, Lemma1Export, Lemma1 | The flat lemma with the count of pieces at one point |
| StripMarks, StripLocal, StripCover, StripRel, StripPieces, StripFold | New marks; joins near one admissible point; pieces of the joined map and their classes |
| StripKernel, StripRadial, StripProb, StripMix | The kernel; share of the pieces where a mark is not exact; averages of random isometries |
| StripPosition, StripSlope, StripFar, StripBlend, StripContact, StripHigh | The blended map and the condition (27) in each layer |
| StripParams, StripNear, StripStart, StripAt, StripNew, StripFull | Choice of the parameters; the strip map near one contact centre |
| StripRun, StripVerts, StripSeq | The run of approximations and the strip map along the whole admissible axis |
| StripSoft, StripAngle, StripPairs, StripShort, StripFinal | The angular term, strict shortness on pairs, the finished strip map |
| StripCoord, StripChart, StripOf, StripFan, StripJoin | Strip coordinates; the strip of a `ConicalFaceState`; conditions (27), (28); coverage by joins |
| JoinSlope, JoinPath, StripPath, StripUnique | First-order change of a join; injectivity along a path of joins; uniqueness of joins near one point |
| JoinSystem, JoinCommit | Gluing of joins over all unprocessed faces to a new `SkeletonState` |
| LipCompact, ConicalOpen, TubeStrip, TubeCone, TubeAng, TubeDeriv, TubeFan | The conical form near the face; tube coordinates of the cofaces; derivative and fan of the new exterior maps |
| TubeData, TubeExt, TubeCover, TubeSystem, TubeState | The new exterior maps and the new state |
| TubeRep, TubeUnique, TubeKinds, TubeNoCollision | Representation of points near the face; no collision |
| TubeSmall, TubeExists, TubeCommit | Existence of the tube and of fine steps; the mark bound; Lemma C |

**The mark bound.** `faceStep_markStepBound n N m_in` is now `stripBound n N m_in`:
`m_in` plus the sum of `2^(c+m)` over the dimensions `d ≤ n` and the numbers `m ≤ m_in`, where
`c = stripCount d N m` is the number of pieces from step 1. The earlier formula had no proof behind
it and was replaced. The final assembly accepts any function of (n, N, m_in), so the target
does not change.

**Changes in internal statements**

- A (for faces with cofaces) also gives `ConicalFaceState.OpenForm` (ConicalOpen.lean): formula (34)
  holds on open sets around the points where C differentiates it. C has this as a hypothesis.
- `flat_contact_sequence` keeps its statement; its proof was split so that C can use the slope
  control with an arbitrary bound.

**Imports.** The modules import MathlibImports.lean instead of the whole of Mathlib. One Lean
process now needs about 3 GB instead of 8 GB. Challenge.lean is unchanged.

### Checks (2026-12-23, Lean and Mathlib v4.37.0)

- `lake build` of all modules registered in lakefile.toml, including Challenge: success.
- AuditSolution.lean: `PL.isometric_approximation` depends on `propext`, `Classical.choice`,
  `Quot.sound` only. All other Audit files give no other axiom.
- The compiled statement of `PL.isometric_approximation` and the definitions it uses
  (`Polyhedron`, `simplex`, `𝔼`, `PiecewiseAffine`, `compactSpace`) are equal to those compiled
  from Challenge.lean.
- Challenge.lean, Solution.lean, comparator.json, lean-toolchain and lake-manifest.json are
  byte-identical to the original files.
- `lake comparator` (bundled with Lean 4.37.0) with comparator.json: accepted, exit code 0.
  It judged exports of Challenge and Solution made with `leanexport` from the existing build
  (`--challenge-from-export`, `--solution-from-export`). It compared the statements, checked the
  axioms and re-checked the whole proof with Lean's kernel. As a control, Challenge
  judged as its own solution is rejected: `Illegal axiom detected: 'sorryAx'`.
- The external checker `nanoda` (bundled with Lean, separate implementation), run on the same export of
  Solution with only the three axioms permitted: accepted, exit code 0.
- Limits of that run: Windows has no sandbox for the Comparator, so it ran with
  `--inadvisably-no-sandbox` and prints "this run is not trustworthy"; and it did not start from a
  clean build. The official procedure is `lake comparator` on Linux with `bubblewrap`
  installed, in a copy of the project without `.lake`, as a normal user. The GitHub workflow
  .github/workflows/comparator.yml does this.
- `verify.sh` itself has not been run; its build and axiom check were run by hand.

## A proved for faces of positive dimension with cofaces (2026-12-23)

Lemma A (§7) is proved for every face with cofaces:
`positive_conical_preparation` in PositivePreparation.lean treats faces with at
least two vertices, and `vertex_conical_preparation` treats vertices. Both use only
`propext`, `Classical.choice` and `Quot.sound` (AuditPositiveA.lean, AuditVertexA.lean).
In FaceStep.lean `faceStep_conical_preparation` now has no placeholder. The only
remaining placeholder is C.

The proof makes a chain of states, each of which is a complete `SkeletonState`:

1. The map of the face `τ` is made smooth near its admissible set (AxisSmooth).
2. Waves along `τ` are added on `τ` and on all the cofaces at once, until the
   longitudinal defect (33) is small on the admissible set (AxisWave, AxisRun,
   AxisPrepare). The waves depend on the foot of the point on `τ`, so they agree on
   common faces. As on maximal faces, many small equal steps replace the exact loop.
3. The transverse derivatives are made orthogonal to the longitudinal ones, and the
   exterior maps become `A(s) + T(s) ζ` in a tube around `τ` (Orthogonalize, AxisOrth).
4. The transverse linear map is turned into the cone `λ r (e + τ' k)`, where `k` is the
   pole coordinate of the direction (ConePole, ConeProfile, ConeTube, ConeTubePert).
5. The normal frame along the strip and the fields of `ConicalFaceState` are
   constructed (NormalFrames, ConeFrame, ConicalAxis).

| Modules | Content |
|---|---|
| SecantCore, FaceNormalization, OpenFaceCoverage, FaceSequence, PairGeometry, SecantModel, FaceNoCollision | No collision of the joined maps when the exterior maps of all unprocessed faces change together |
| MultiMap, MultiCommit, LateConditions, LateFan, LongConditions | The new state obtained from such a change; conditions (27), (28) and the short bounds |
| FaceTube, AxisTube, StateShrink, Perturbation, TubePerturbation, AxisPush, AxisFan | Tube coordinates around a face with cofaces and perturbations supported in the tube |
| NormalProjection, TransverseFrames, OrthogonalRest, OrthogonalPair, Orthogonalize | The orthogonal step |
| PlaneWave, WaveLim, AxisTransfer, AxisOrth, AxisWave, AxisSmooth, AxisRun, AxisPrepare | Smoothing and waves along the face |
| ConeFreeze, ConeTube, ConeTubePert, NormalFrames, ConePole, ConeProfile, ConeFrame, ConicalAxis, PositivePreparation | The conical step and the final theorem |

**One internal definition changed.** While the axis `τ` is being prepared, the
immersion condition of `SkeletonState` (`extMap_imm`) for a coface of `τ` is now
required only at points of the coface itself away from `τ`, and no longer on the whole
open exterior domain (`immExterior` in SkeletonState.lean). In
codimension one there is an obstruction to an extension that is an immersion on a
full neighbourhood of the axis. For ordinary states, with no axis, the condition is unchanged.
C starts from a state with an axis, so its proof has to work with the weaker condition.

The interface `ConicalFaceState` itself was not changed: every field could be
constructed, including the bound (33), the axis derivatives and the dependence
on the base point, which the vertex case did not test.

### What remains

1. C, `faceStep_mollified_strip_and_injectivity` (§§9–12), starting from a
   `ConicalFaceState`.
2. `faceStep_markStepBound` is still not justified by a cell-count estimate. It
   is part of the statement of C. The assembly accepts any function of
   (n, N, m_in) in its place.

The target still depends on `sorryAx` through C. The lists of remaining work in
A in the sections below are obsolete.

## A proved for vertices with cofaces (2026-12-23)

Lemma A (§7) is proved for a vertex: `vertex_conical_preparation` in
VertexConical.lean, with only `propext`, `Classical.choice` and `Quot.sound`
(AuditVertexA.lean). It constructs a `ConicalFaceState`, so the interface below
now has an instance, and no field had to be changed. The target and its
hypotheses are unchanged. In FaceStep.lean, `faceStep_conical_preparation` is
now a theorem that combines this case with the remaining placeholder
`faceStep_conical_preparation_positive`, for faces with at least two vertices.

| Module | Result |
|---|---|
| VertexCone | Projective coordinate of a direction with respect to a pole; short cones and lower bounds for them |
| VertexBlend | Slowly varying cutoffs and the bounds that survive blending two maps |
| VertexFan, VertexGerm | A common pole for all the cofaces; the change of a short map into an exact cone near the vertex, with a lower bound across cofaces |
| VertexStar | The tangent sectors at a vertex of a `SkeletonState` form such a fan |
| VertexMove | The new map and the new exterior maps |
| VertexCommit | The new `SkeletonState`, with (27), (28) and the short bounds |
| VertexConical | The `ConicalFaceState` and the theorem |

No waves are used. Near the vertex every exterior map becomes
`A + λ r (e + τ k)`, where `r` is the distance to the vertex, `e` is the common
pole and `k` is the projective coordinate of the direction; this is (34) with the
angular map `λ τ k`. A vertex has no tangent directions, so the bound (33), the
axis derivatives and the dependence on a base point are trivial here. The vertex
case therefore does not test those fields; they are tested only by a face of
positive dimension.

## A proved on maximal faces; new interface between A and C (2026-12-22)

Lemma A (§7) is proved for a maximal face with at least two vertices:
`maximal_face_preparation` in MaximalPreparation.lean, with only `propext`,
`Classical.choice` and `Quot.sound` (AuditMaximalA.lean). Together with D, the
whole step for a maximal face is now free of placeholders. The target and its
hypotheses are unchanged. The sections below are earlier checkpoints; their
lists of remaining work in A are obsolete for maximal faces.

| Module | Result |
|---|---|
| SecantAlgebra, SecantLimit | Two joins over one limiting exterior point cannot collide if the limiting secants keep the contact columns and the angle bound |
| ExteriorNoncollision | The collision cases of D without its flat approximation, for reuse in A |
| ExteriorReplacement | Update of the state when the exterior map of a maximal face is replaced |
| ExteriorSequence, ExteriorSequenceCommit | A converging sequence of smooth exterior maps gives new states for all late indices |
| SecantCluster | Secants of the maps lie in the convex set of limiting derivatives |
| ContactFrames | Isometric frames of the contact space; (27), (28) in chart form |
| WaveNoCollision, ContactPersistence | Noncollision; (27) and (28) persist with an arbitrarily small loss |
| WaveAlgebra, WaveAnalysis, WaveFields, WaveTools | Metric of one harmonic wave, smooth realization, continuous normal directions |
| WaveStep | One wave applied to the state |
| MetricSplit | The positive correction (35): squares of covectors annihilating the contacts |
| ProjectivePhase | A phase with prescribed differential, constant along the rays from the marks |
| WaveRun | A finite plan of waves, with added errors |
| LocalPlan, MaximalPreparation | Local phases, partition of unity, and the bound (33) on the whole admissible set |

Differences from the text of §7: the wave is
`(1/2λ) sin(2λψ) P − (1/λ) cos(λψ) Q` instead of the exact loop, so that its
metric has a fourth-order error; each amplitude is therefore divided among
many equal waves. The derivative condition is checked on limits of
derivatives, not on the path of the wave parameter.

### The new interface

A face with cofaces needs the conical form (34), which `PreparedFaceState` does
not contain. The new structure `ConicalFaceState` (ConicalState.lean) extends it
by the data of (34): the tube, the speed λ, the normal field, the frame of the
complement to dG, one angular map for all the cofaces (injective, with injective
differential fans), formula (34), and strict inactivity of the marks outside the face. The angular amplitude is
bounded by a function `amp` of the strictness margin of the strip G; C chooses
this function, since §11 needs the amplitude to be small relative to the margin.

`ConicalFaceState` was written by comparison with §§7–11. The formula is not
differentiable on the axis; this is consistent, because a prepared state has the
type `SkeletonState X N (some τ)`, which asks for no derivative there. The global
normal field and frame rely on the contractibility of the admissible set of τ
(§7); this is not formalized. The structure has been constructed only for a
vertex, so its fields may still have to be adjusted during the proof of A for
faces of positive dimension or of C.

### What remains

1. A for a face of positive dimension with cofaces,
   `faceStep_conical_preparation_positive` (§7): construct a `ConicalFaceState`.
2. C, `faceStep_mollified_strip_and_injectivity` (§§9–12), now starting from
   a `ConicalFaceState`.

`faceStep_markStepBound` is still not justified by a cell-count estimate. The
assembly accepts any function of (n, N, m_in) in its place.

The target still depends on `sorryAx` through these two statements.

## D proved: maximal-face noncollision (2026-12-22)

`faceStep_top_simplex_noncolliding_sequence` in FaceStep.lean no longer has a
placeholder. It follows from `maximal_noncolliding_sequence`, with only
`propext`, `Classical.choice` and `Quot.sound` (AuditMaximalD.lean). The
statement of D, the target and its hypotheses are unchanged. The sections
below are earlier checkpoints; their lists of remaining work in D are obsolete.

| Module | Result |
|---|---|
| FlatContactFrames | Matrix form of the normalized contact frames; default polar and constraint data away from contacts |
| FlatListFrame | Frame of one rigid mark list; the joined slope bound passes to limiting contacts |
| FlatContactSetup | Complete constraint data of Lemma1 built from exact contacts on a compact set, with at most 2^m overlapping domains |
| FlatContactSequence | Flat approximations whose joined affine extensions are uniformly close to one isometry near each old admissible point |
| MaximalControlled | Transport to the chart of a maximal face of any dimension through intrinsic coordinates |
| MaximalSecant | Localization along the comparison segment and the secant contradiction for two joined points |
| MaximalLimitSide | Extraction of limiting contact lists; normalization of two sides; collisions with processed faces |
| MaximalNoncollision | All collision cases, and lemma D |

### What remains

1. A, `faceStep_tubular_and_prep_positive` (§7).
2. C, `faceStep_mollified_strip_and_injectivity` (§§9-12).

Two points about the interface should be settled before work on C:

- `PreparedFaceState` records the longitudinal bound (33) but not the conical
  form (34) around the face, which §§8-12 use. C may therefore not be provable
  from its present hypotheses. This is an observation from reading the
  manuscript against the Lean structure, not a proved counterexample. Likely
  remedies are to add the data of (34) to `PreparedFaceState`, or to merge A and C.
- `faceStep_markStepBound` is still not justified by a cell-count estimate.
  The assembly accepts any function of (n, N, m_in) in its place.

The target still depends on `sorryAx` through A and C.

## D: controlled flat approximants and contact data (2026-12-22, earlier)

The new modules close several concrete interfaces needed for the maximal-face
step. No change to the statement or placeholders in FaceStep.lean.

| Module | Result |
|---|---|
| PolarContactBridge | Cayley and metric defects are comparable in both directions; (27) implies (5); construction of the actual ConstraintData |
| PreparedDContact | Polar data exist on the prepared face; in full dimension, the actual state implies T ≤ 2ζ and γ ≤ 2η₀+2ζ at all exact contact lists |
| ExteriorReserveInside | Reserve with automatic coverage inside any open neighborhood of the old admissible set |
| ReserveShortControl | Finite rigid approximation on a neighborhood is short on the entire nonconvex reserve, given the strict old margin; extension retains the values and rigid pieces |
| DFlatApprox | Direct use of checked Lemma1 produces a fixed exterior family and controlled approximants for all accuracies, once its neighborhood and constraint data are supplied |
| StableActiveLists | Every actual active list is contained in an arbitrarily nearby old active list for a uniform positive accuracy |
| ContactDomainOverlap | Closed thickened contact domains have no new simultaneous lists; at most 2^m overlapping list domains |
| NormalizedContactColumns | Independently normalized orthogonal moving columns produce continuous orthonormal frames near contacts, with exact projections at contacts |
| JoinSlopeLimit | Matrix correction is continuous at an invertible denominator, and a strict limiting operator-norm slope bound survives along the actual contact frames |
| MatrixJoinAffine | The corrected matrix is the exact linear part of an affine isometry realizing the supported joins |

Remaining in D:
1. Assemble the continuous frames and polar data into a single family of
   ConstraintData on the closed neighborhoods, with the uniform tolerance
   and the bound on the number of simultaneous domains. The individual
   quantitative inputs and the overlap bound are now available. For a
   lower-dimensional maximal simplex, restrict to its intrinsic Euclidean
   coordinates (or construct a controlled normal extension); the current
   full-dimensional bound is intentionally not asserted on arbitrary
   ambient normal vectors.
2. Apply the controlled flat approximation and the limiting slope-transfer
   lemma to the actual supported representations of every point of a
   comparison segment. Complete the compactness/normalization argument for
   limiting coincident pairs, including pairs in distinct simplices and
   the zero-exterior-mass limit. Existing JoinNormalization, JoinSegmentLocalization,
   JoinSecantTransfer, SeparationSequence supply the algebraic steps,
   but they are not yet assembled to prove
   faceStep_top_simplex_noncolliding_sequence.

These remain mathematical obligations, not Lean syntax fixes. The final
target still depends on sorryAx. The overlap theorem also applies to C's
constraint domains, but it does not supply C's initial-cell or new-mark
bound.

## Analytical bridges and verified flat lemma (2026-12-22)

The original full Lemma1.lean (15,621 lines) has now compiled. Both
`lemma1_flat_with_constraints` and `polar_decomposition_exists`
pass the independent audit (CHECKED_FLAT.txt).

| Module | Verified reduction |
|---|---|
| JoinedSlope | Operator form of (22) from normalized flat estimates and inverse control |
| FlatSlopeTransfer | Direct application to the actual polar and constraint matrices of Lemma1 |
| ShortExtension | Extend a short map from an arbitrary subset without changing its values |
| ControlledExterior | Turn a controlled short map on the reserve into an exterior approximation |
| JoinSecantTransfer | Actual join representations, finite affine classes and lower secant bound |
| ContactMetricCorrection | Factor the positive defect on the complement of the contact space |
| ContactFrameFixed | Keep the fixed frame and add one normalized moving direction |
| ProjectiveCorrugationChart | Linearize the fractional phase by a projective coordinate change |
| FaceGluing | Agreement of cross-face rigid formulas and gluing of short maps |
| BoundedCorrection | At most a factor of 2 per mark in finite rigid correction cover |
| SeparationSequence | Sequential noncollision implies one common positive separation radius |

The 32 declarations are checked in AuditBridges.lean (CHECKED_BRIDGES.txt).
D is reduced in FaceStep.lean to the existence of a sequence of actual
approximants with no limiting coincident distinct pairs; the uniform
cover then follows by compactness. This sequence has not been constructed.
The original finite approximation lemma has not yet been strengthened
to include the uniform cell-count addendum used in C. In particular,
the existing explicit `faceStep_markStepBound` has not been justified by
such a cell-count estimate. BoundedCorrection controls only the mark
correction multiplier, not the initial number of local pieces.
A still requires global compatible preparation and uniform estimates.
The final target has not passed the no-sorryAx check.

## Exterior coverage without contact inversion (2026-12-22)

The fixed exterior reserve and all of the coverage and approximation
requirements of D are now independent of A. The construction works on
relative faces, including lower-dimensional faces of the complex.

| Module | Result |
|---|---|
| JoinLimit | Compactness of join representations and closed coverage |
| SmoothShortApprox | Smooth Lipschitz and strictly short approximations |
| StableJoinCoverage | Uniform admissibility and coverage without contact inversion |
| FaceCoverageNoInverse | Coverage for the actual state and mark list |
| ExteriorReserve | Compact relative reserve inside the unprocessed face |
| ExteriorPLApprox | Nonexpansive retraction and finite rigid approximation on a compact set |
| MaximalExteriorCore | Fixed family, arbitrary finite rigid approximations, automatic coverage, and conversion to the original D candidate |
| JoinSegmentLocalization | Direct localization for actual join representations along a segment |

The remaining D obligation is now
`faceStep_top_simplex_separating_approximation` in FaceStep.lean:
select a fixed family and one common injectivity cover, and for every
positive error choose a finite rigid approximation that separates points.
Existence of the family and nonseparating approximations is unconditional.
Uniform separation has not been proved. A and C remain open as before.
The Comparator statement is unchanged.

All 22 declarations in AuditCoverage.lean passed the independent
axiom audit (CHECKED_COVERAGE.txt) with only propext, Classical.choice,
and Quot.sound. The build of Solution and JoinSegmentLocalization
succeeded under Lean v4.37.0. The final target still depends on sorryAx, as recorded in
CHECKED_TARGET.txt.

## Previous joined maximal-face update (2026-12-22)

The full `lake build Solution ExteriorRetraction OldFaceCoverage` succeeds.
The final target has axioms `propext`, `Classical.choice`, `Quot.sound`,
**and `sorryAx`**, so this is not a certified submission.

- `FacePreparationCommit`: restricting the derivative axis and preparation
  from a longitudinal bound; vertices need no corrugation at all.
- `JoinedFaceCommit`: exact distance between joins with the same active
  support and rigid exterior chart; finitely many closed convex affine
  pieces without contact inversion; continuous replacement, hyperplanes,
  and complete maximal-face state update on a fixed injectivity cover.
- `OldFaceCoverage`: extend old join representations up to the closed face;
  zero exterior mass on processed faces; local-to-global coverage on a
  minimal unprocessed face using connectedness and compactness, and strict
  barycenter admissibility stable under one uniform positive target error.
- `MaximalExterior`: derive boundary agreement and uniform closeness from
  the exterior map, then commit the new state. Neither the mark bound nor
  the differential bound increases. Coverage and separation still need proof.
- `FaceCorrugationBase` / `FaceCorrugationExact`: split the old long file;
  repair the exact wave estimate, in particular its smallness conditions.
  `continuous_exact_corrugation_step` now compiles and passes its axiom audit.
- `StripChangeOfVariables`: exact affine change of variables in the Haar
  integral, derivative of the inverse affine trajectory, the Jacobian
  derivative identity, and dominated differentiation of the transformed
  smooth kernel. The changed-variable derivative implies the original
  derivative without any additional differentiability assumption on the
  rough function. This supplies the analytic change-of-variables step of C4
  under the stated local integrable Lipschitz and measurability premises;
  these premises for the actual strip and the subsequent uniform geometric
  estimates still need proof.

The 31 new independent declarations are audited by `AuditJoined.lean`;
see `CHECKED_JOINED.txt`. The original huge `Lemma1.lean` is preserved,
at that checkpoint had not been rebuilt in full (now verified above). Unused imports of its chain were removed
from the corrugation module to allow independent checking.

The three global obligations at that checkpoint in `FaceStep.lean` are:

1. `faceStep_tubular_and_prep_positive`: global preparation for faces with
   at least two vertices, including coherent modifications of the state.
2. `faceStep_mollified_strip_and_injectivity`: nonmaximal strip transition,
   restored link, quantitative separation, and state assembly.
3. `faceStep_top_simplex_joined_geometry`: the exterior approximation with
   finite rigid pieces, actual coverage and uniform local separation on a
   common injectivity cover. Everything after that candidate is established.

The original A and D interfaces now have complete *conditional* proof
bodies using these smaller obligations. No target hypothesis was changed.

## Formalization of the simplified proofs (2026-12-22)

The new modules turn several arguments in SIMPLIFICATIONS.ru.md into
independent Lean theorems. All four modules built successfully; 35 theorems
and 5 definitions pass the axiom audit (AuditSimplified.lean, output in
CHECKED_SIMPLIFICATIONS.txt). The full target has not been certified.

| Module | Checked reduction | Remaining application |
|---|---|---|
| SimplifiedStep | Trigonometric wave primitives, exact metric and error, forward component, projective phase derivative and annihilation | Smooth local waves on compact contact charts, patch assembly, tolerance selection |
| SimplifiedStep | Contact ball equivalence, barycentric defect, contact gap, collision estimate | Apply to actual strip distributions and the restored link |
| SimplifiedStep | Freeze exterior points without changing weights; quantitative localization, separation, mass comparison and exact limit coincidence | Establish the hypotheses from the actual common exterior, and prove uniform injectivity |
| SimplifiedStrip | Bochner variance and centered-noise energy, positive variance lower bound, differentiation along bounded affine trajectories (first line of C4), squared-density bad-set estimate | Change of variables and the second derivative identity for the actual mollifier, uniform strip estimates |
| SimplifiedAffineJoin | One affine isometry for the entire fixed active support and affine exterior formula, affine contact-defect derivative | Produce finitely many actual compact pieces with invertible contact operators and prove coverage |
| RankMarks | Extreme points have full-rank active constraints; compact halfspace intersections are convex hulls of at most 2^m vertices | Bound the number of local inequalities for the actual wedge and transmit the resulting bound to SkeletonState |

A, C, D themselves are not proved. No new placeholders are added in
these four reduction modules. In particular, an abstract estimate with
premises proved is not a substitute for constructing the geometric
objects that satisfy those premises. The weighted identity is an
explicit premise of bad_probability_from_weighted_identity. The
affine-piece theorem assumes an inverse to the contact operator.
The 2^m bound counts vertices of one compact polyhedron, not the
number of marks in the actual face step.

## Relative face folding (2026-12-22)

The unchanged declaration `faceStep_lemma3_extension` (B) is now proved in
`FaceFold.lean`, independently of the unfinished global gluing. The proof
uses finite metric interpolation rather than a transverse wedge:

1. The bounded coordinatewise integer-lattice fold has a finite isometric
   cover on every closed ball. Start on a sufficiently large ball and use
   the checked finite mark correction theorem in `Correction.lean`.
2. A finite net of a compact convex domain controls the uniform error of
   the resulting short map. The Gram argument extends each rigid subset to
   an affine isometry, and barycentric rigidity makes its coincidence set
   closed and convex.
3. Refine the old processed boundary by its hyperplanes. Interpolate the
   finitely many vertices of that refinement; compatibility of charts and
   barycentric rigidity then enforce exact agreement throughout the old boundary.
4. Extend the small continuous variation by Tietze extension and radial
   clipping, and use `hyperplanes_for_simplex_isom` for the new cuts.
   New marks are taken from the induced face refinement, excluding points
   on the old processed skeleton.

`relative_face_fold_supported` fixes any additional closed subset whose
intersection with the new face is already processed.
`maximal_face_fold_except_injectivity` specializes this to a maximal face:
it gives the exact fold, uniform closeness, shortness and agreement on
all other faces needed by `SkeletonState.commit_maximal_fold`.

**Scope:** this is a proof of the existing B statement, not a proof of the
full §8 transverse wedge. Its conclusion does not guarantee the three
uniform cell properties, control of the marked joins on cofaces, or
local injectivity. Those are indispensable in the remaining C and D
constructions. The final Comparator target is unchanged, and no new
axioms or placeholders have been introduced.

The auxiliary geometry of §7 was also strengthened in `TubeCoherence.lean`:
affine orthogonal projection commutes with affine isometries; overlapping
charts extend to an affine isometry on the chart space; the longitudinal
projection is a unique point of the common auxiliary affine span and agrees
on cofaces. Together with the previously checked radius equality this
provides both common tubular coordinates. The strict gap for off-face
marks is uniform over the compact admissible trace, and a single positive
reserve works for every incident coface and every off-face mark after small
source and target perturbations. Link preparation and the global corrugation
still need construction.

The fixed-coface fan geometry is developed further in
`TransverseFan.lean`: at a relative-interior point the longitudinal
directions are lineality directions of every incident tangent cone;
the tangent cone stays constant throughout the relative interior of the
base face. Orthogonal projection onto the complement of the image of
the longitudinal directions retains a lower transverse secant estimate.

A new cancellation argument in `ConeCancellation.lean` provides
the uniformity missing from a pointwise compactness argument.
For a fixed finite list of generators $p_i$, every nonnegative
representation $x=\sum_i a_i p_i$ admits a coordinatewise smaller
representation $b_i\leq a_i$ of the same vector with
$\sum_i b_i\leq C\|x\|$. Minimize the mass on the compact fiber
$0\leq b_i\leq a_i$; its positive support cannot contain a normalized
nonnegative zero relation. There are finitely many supports, so the
norm on the union of their kernel-free normalized coefficient simplices
has a positive minimum. In a pair of cones apply this to the combined
list $p_i,-q_j$. The removed coefficients describe the same point of
both cones, hence compatible linear sector maps cancel them. This bounds
both remaining vectors by a constant times the source secant, and yields
a uniform secant perturbation estimate even for arbitrarily large
individual arguments. `UniformFan.lean` applies compactness of the
parameter set and continuity of the slopes to the actual skeleton state
on the relative-interior admissible trace. The relative-interior
premise is now derived from the original processed-boundary condition:
all barycentric weights must be positive because otherwise the point lies
on a processed proper face; a positive combination lies in the relative
interior by the intrinsic open-segment theorem. The full incident and
normal-projected transverse lower bounds therefore hold uniformly on the
next face under the original induction hypotheses.

The 37 results in `AuditFaceFold.lean` were checked with Lean 4.37.0 and
depend only on `propext`, `Classical.choice`, and `Quot.sound`.
The full `Lemma1` compilation was again interrupted to free resources
for the independent new modules. The complete `FaceStep` and `Solution`
have not been compiled in this revision.

## New analytic and geometric reductions (2026-12-21; historical)

The local existence argument of Lemma 2 has been replaced by coercive
variational inequalities. This is a constructive proof of existence
near a positive-exterior-mass configuration, including dependent
active lists, without the manuscript's finite-candidate regularization.
It does not claim local existence at zero exterior mass or outside the
specified admissible neighborhood.

| Module | Main contribution |
|---|---|
| `TangentGeometry`, `SectorBounds`, `IncidentFan` | Actual simplex tangent sector equals the finitely generated cone of displacements of vertices. Graph cones have closed pairwise differences, hence an injective incident derivative has a uniform lower secant bound. Derivatives agree on shared rays. Added the cross-sector conditions to the induction state and checked the base and isolated vertex. |
| `NormalTransport` | Continuous projection transport and orthonormalization on a compact parameter domain via a uniform finite subdivision. This supplies continuous normal frames where a continuous projection family and contraction are constructed; differentiable normal frames in §7/§11 still require localization/smoothing. |
| `CompactShort` | Local affine-piece shortness plus a fixed compact buffer and uniform strict gap of the old exterior imply shortness on a compact set; avoid estimating distant pairs from local derivatives. The finite closed cover argument was reused in a separate checked module. The large original `Lemma1.lean` is kept byte-for-byte unchanged because a complete recompilation did not finish. |
| `ActiveFrame`, `ActiveGeometry` | Equal Gram matrices give an isometry on the span even for dependent lists. A faithful chart on a simplex is affinely independent on its vertices. The simplex meets a subface affine span precisely in that subface. The active mass functional follows directly from the processed subface in `SkeletonState`. |
| `SmoothJoinLocal`, `SmoothGlobal` | Strict derivative of the smooth VI (18), invertibility/coercivity, local solution, reconstruction of weighted joins, extension to inactive marks, shifting to an arbitrary base, and global relative continuation. |
| `PLJoinCoercive`, `PLJoinLocal`, `PLTangentFan` | Strongly monotone PL VI (17), homogeneous tangent fan from finite convex affine pieces, transfer to arbitrary positive-mass base joins and relative global PL continuation. The only inverse hypothesis is the full active contact matrix on each incident piece. |
| `JoinCoverage` | Compact join parameter space; relative existence from open and closed coverage. Shortness of the constructed extension follows on the whole closure. No need for a separately proved local homeomorphism or covering degree. |
| `PieceSecant` | A finite closed affine cover with slopes near one fixed isometry gives a lower secant bound on a convex set (in particular on the comparing segment in §13). No explicit integration over pieces is needed. |
| `MaximalCommit` | Commit a maximal-face fold into the actual ordinary skeleton state, with unchanged old marks, differential tolerance, and other exterior formulas. Merge hyperplanes and dispose of the temporary axis. Input: an actual locally injective continuous short fold that fixes the other faces. |

### Main simplification of Lemma 2

For a contraction \(B\) on a finite-dimensional inner product space and
injective \(I-B\), the identity
\[
  2\langle (I-B)v,v\rangle
  = \|v\|^2-\|Bv\|^2+\|(I-B)v\|^2
\]
gives positive coercivity by the inverse norm of \(I-B\). On every
affine piece the corresponding parameterized variational inequality
is strongly monotone. A scaled forward step is uniformly contractive;
the finite closed cover lemma makes this global on a convex domain.
The projection fixed-point argument in `Lemma2Local` then gives local
existence without differentiating a choice of piece or taking limits of
regularized equations. The finite affine cover from Lemma 1 is enough
for the homogeneous PL fan: dilate the incident pieces, take their
closures, and use shortness to prove the formulas agree at common
directions. Nonincident pieces can be discarded (or duplicated from an
incident slope).

### Verification of this revision

- All fifteen new modules built successfully: `TangentGeometry`, `SectorBounds`, `NormalTransport`, `JoinCoverage`, `SmoothJoinLocal`, `IncidentFan`, `CompactShort`, `ActiveFrame`, `SmoothGlobal`, `PLJoinCoercive`, `PLJoinLocal`, `ActiveGeometry`, `PLTangentFan`, `PieceSecant`, and `MaximalCommit`.
- `AuditAdvanced.lean` printed axiom dependencies for 50 new theorems and three updated base/vertex results: all 53 use only `propext`, `Classical.choice`, `Quot.sound`.
- `FaceStepBase`, `JoinNormalization`, and `SolutionAssembly` rebuilt against the revised state.
- `Lemma1.lean` is byte-for-byte the preceding checkpoint's source; a full recompilation was interrupted and its status is not established here. The complete updated `FaceStep` and `Solution` have not been checked. Four existing construction placeholders remain; no new placeholders were inserted.
- `Challenge.lean`, `comparator.json`, `lean-toolchain` and `lake-manifest.json` are unchanged byte for byte.

### Remaining geometric connections

- The smooth local theorem is integrated with the actual state at
  regular exterior points in the ambient interior of the simplex chart
  (`SkeletonState.smooth_local_coverage_interior`). For a lower
  dimensional simplex it must be applied in its relative Euclidean
  chart, not by pretending its image has ambient interior.
- For §8 and §13 the PL continuation theorem
  `lemma3_pl_relative_extension` takes a compact exterior, positive
  mass away from the processed skeleton, actual active frame, local
  affine cover, invertibility of each incident contact matrix, and an
  admissibility collar. It yields a short extension on the closure of
  the relative connected set. Derive these hypotheses from each
  particular flat-lemma output. In particular the actual new admissible
  set and the persistence of the one-processed-face condition still
  require proofs.
- The fan and normal-frame theorems provide mathematical tools for
  §7 and §11 but do not construct the simultaneous tubular
  neighborhoods, corrugation, cutoff, entire strip transition, or
  preserve all the state invariants automatically.
- Still missing: formal support extraction and actual source comparison
  through (29), the uniform locality of new cells and marks, and
  interpolated exterior localization for the final injectivity estimates. For the maximal-face case, after localization the comparison of slopes to one isometry can use `piecewiseAffine_secant_lower`; after constructing the fold use `SkeletonState.commit_maximal_fold` to transfer the state fields.

## Old-mark normalization and localization (§§6, 12)

`JoinNormalization.lean` contains the following checked results.

| Declarations | Use |
|---|---|
| `normalization_cone_of_eq`, `normalization_cone_limit`, `limit_cone_normalization`, `normalization_of_limits`, `normalization_sequence` | Complete normalized limiting-cone argument (29), including vanishing masses and the case of a zero second mass, conditional on valid old representations and old source uniqueness. The reconstructed weights use a common multiplier (1-sM) at the boundary. |
| `MarkedJoin.realized_by_short`, `SkeletonState.realize_active_join` | The actual old P realizes every admissible convex representation of an active list, even at zero external mass. Derived from the stored shortness, agreement, and compatibility fields. |
| `MarkedJoin.exterior_unique_distinct`, `simplex_external_mass_unique` | Old exterior point uniqueness for distinct supported lists by the strict cross-defect inequality, followed by mass uniqueness directly from barycentric coordinates of the common face. No supporting functional needs to be chosen. |
| `positive_weight_mem_face`, `positive_weight_mem_common_face`, `Polyhedron.lift_join_chart`, `SkeletonState.positive_join_outside_processed` | Lift chart equalities to the ambient realization, restrict positive supports to the common face, and exclude a positive exterior mass on the processed skeleton. |
| `exists_homogeneous_inverse`, `grouped_source_normalization` | First line of (56), using an inverse affine contact frame on homogeneous coordinates. The normalized displacement tends to zero without a bound on individual signed weights. |
| `grouped_height`, `grouped_height_bounds`, `interpolated_group_bound` | Height bounds in (56) and localization of the formal interpolated exterior argument along a comparing segment, uniform in the interpolation parameter. |
| `affine_contact_error`, `contact_centered_difference`, `squared_norm_difference_bound`, `centered_complementarity` | Equation (31) with explicit quadratic and affine errors, independent of bounds on the individual weight differences. |

### Actual old configurations and maximal-face normalization

The following checked modules specialize the abstract normalization to the
actual state. In particular, old injectivity is only required on the
polyhedron (not an artificial ambient extension).

| Module / declaration | Result |
|---|---|
| `OldActiveConfig`: `image_point`, `zero_processed`, `positive_outside` | Every valid combination of a fixed exact old active list realizes the old map. Zero exterior mass lies in a single processed simplex; positive mass lies outside all processed simplices. |
| `OldActiveConfig.maximal_source_unique` | If one face is maximal with processed proper boundary, equality of the old source combinations forces the same face, same exterior point and same positive mass. No general inter-sector uniqueness is needed. |
| `OldActiveNormalization`: `normalization_sequence_on`, `OldActiveConfig.normalized_sequence` | Actual-state version of (29), including vanishing masses. For fixed limiting active lists and convergent weights, the exterior points and labels coincide and the mass ratio tends to one; homogeneous lifting is automatic. |
| `OldActiveConfig.no_processed_collision_sequence` | A collision with a second side contained in a fixed processed affine cell is impossible under the finite homogeneous representation and compactness premises. |
| `ActiveListExtraction`: `finite_const_subseq`, `sum_restrict_support`, `limit_old_config` | Freeze finite labels, restrict sums to supported indices, and obtain actual old active configuration from limits of short exterior formulas on the compact reserve. |
| `CommonActiveInverse`: `exists_common_inverse_chart`, `grouped_chart_normalization` | A common homogeneous inverse on the union of the old active lists exists even if the lists overlap or are dependent. It proves the first line of (56) in the actual common chart. |

Remaining integration for D:
1. Apply the finite-label extraction to the actual joined collision sequence,
   including a processed second side (extract a finite convex representation
   of its processed affine cell). Extract the convergent weights, exterior
   points, and bounded mass ratio simultaneously, and specialize the checked
   normalization. For the old unprocessed side use its old admissible
   representation; for the changed side use the reserve.
2. The height bounds and the first line of (56) are now available; use the
   source version of (29) to localize actual exterior points along the
   comparing segment. Supply (59) and invoke the small-radius separation (60).
3. For the large-radius estimate rewrite exact complementarity using (30),
   absorb the centered and affine errors from (31), and derive the secant
   approximation (32) for the chosen flat output. The approximation must be
   chosen with the necessary flat derivative/slope control; the arbitrary
   finite rigid approximation is not enough.

Audit: `lake build ActiveListExtraction CommonActiveInverse && lake env lean AuditDNormalization.lean`.
The new modules do not remove the global D placeholder by themselves.


## Finite fans and the large-radius case

Run `lake build FanProjection && lake env lean AuditFan.lean`. The import in
`FaceStep.lean` makes the results available. At that revision the four global constructions
below still needed proofs.

* **§5.** `finite_fan_projection_lower` gives a uniform positive lower
  constant for every translate by the contact block. Encode the graph in
  a Euclidean space, with one list of generators per sector. Pad shorter
  lists with zeros. The difference of two cones is generated by the first
  list and the negative of the second. Compactness on the unit sphere of
  this closed difference set replaces triangulation of the inverse.
* **§11.** `FanBound` tests (28) against every contact vector and every
  translate. `restored_fan_bound` gives tolerance `2*(δ+μ)`. Use
  `return_layer_estimate` for its perturbation premise with
  `μ = 2*C*(1+1/d)*M*sqrt l`. Its proof uses a gap from the affine span,
  allowing signed coefficients. In the inner layer, supply the perturbation
  estimate by choosing the amplitude after fixing the mesh and R.
* **§12.** `FanBound.add_normal` handles the two orthogonal increments
  in the large-radius comparison. For `D = A ∘ L`, the metric identity
  rewrites the square root in `FanBound` as `‖H z‖`.
  `large_radius_no_collision` combines (30)–(32) with explicit errors.
  Choose fixed M and C at least one bounding the inverse deficit and
  the geometric scale. Require slope at most 1/8 and fan tolerance at most
  1/4. The sufficient error threshold is
  `1024*C*(M+2)^2*ε ≤ d`. The proof includes the zero weight difference.

### Integration still required

1. The tangent sectors, graph-generation argument, and cross-sector estimate are now formalized in `TangentGeometry`, `SectorBounds`, and `IncidentFan` (see the new section below). Preservation through §§7–11 remains.
2. On the return layer supply the uniform affine gap, the derivative split,
   the polar frame and fixed deficit bound. The analytic estimates do not
   construct the frame or prove admissibility of the changed formula.
3. For a putative collision derive the geometric scale and common error
   from the grouped representations. The mixed-radius branch uses
   `l = o(d)`. In the small-radius branch one still needs localization and
   the independent-height derivative estimates (59) before invoking (60).

## Remaining global obligations

| Lean declaration in `FaceStep.lean` | Manuscript | Work required |
|---|---|---|
| `faceStep_tubular_and_prep` | §7 | Coherent relative longitudinal coordinates, radius, exclusion of off-face marks, transverse projection bound, and compact uniformity of the fixed fan are proved. Construct the prepared link and corrugation with retained contact estimates and injectivity. |
| `faceStep_mollified_strip_and_injectivity` | §§8–12 | Construct the transverse wedge and prove its three uniform cell properties (not asserted by B). Cutoff and convolution, old/new contact compatibility, bounds on bad pieces, link restoration, secant separation. |
| `faceStep_top_simplex_hyperplanes` | §13 | Establish an injectivity-controlled fold, by the constrained flat lemma and PL continuation, with common secant estimates near the processed boundary. The exact-fold, support, shortness and state-update parts are factored out; the free fold from B does not ensure injectivity. |

The three remaining placeholders are real mathematical construction obligations. Making the declarations weaker or moving their proofs to new axioms does not solve the Comparator target. `Solution.lean` invokes these lemmas through `faceStep_addFace`; the absence of `sorry` in the final declaration's body does not certify it.

## Corrections to proof interfaces

- `SkeletonState.diff_contact_cond`: the image of the contact frame must be exactly the span of the active secants, as in §5. Containment alone quantifies over unconstrained extra columns of `V` and imposes false slope conditions on those columns. The isolated-vertex transition keeps the old marks unchanged, since the isolated vertex is absent from all subsequent exterior faces. The simplified proof is now in `FaceStepBase.lean`.
- `DiffContactCond` represents (27) only. Equation (28) is now represented by `SkeletonState.diff_fan_bound` with the actual ambient tangent sectors; `diff_fan_injective` stores injectivity across sectors. The base state and isolated-vertex step have proofs. The face transition must preserve both fields.
- `PreparedFaceState.defect_bound` now concerns the tangent direction of the face, as in (33). On the axis the reviewed manuscript permits a conical, rather than linear, transverse term (34). This interface has now been corrected: `PreparedFaceState.state : SkeletonState X N (some τ)` uses `regularExterior` to exclude the affine axis on proper cofaces. The ordinary induction state is `SkeletonState X N none`. The full conical preparation and its restoration in §9 still need construction. The fixed final target does not change.
- `StripExtensionData` now requires actual agreement on the processed skeleton, actual piecewise isometry on the face, and correct mark images. The previous fields admitted the old map and an empty list of cuts even if the face was not isometric. The remaining §8 cell addendum (local sharing of an isometric mark, uniform bounds for rigid subsets, and quantitative chord locality) still needs formal statements tied to the same flat-lemma output.
- In §11 the normal frame in (54) must be constructed only on a neighborhood of the approximately admissible set, not an entire tube. The mixed-block bound on the return layer is of order `sqrt l`, as in the revised manuscript.

## Added topological reduction

`ExteriorRetraction.lean`: the exterior-argument map is continuous by compactness of the marked-join parameter set and uniqueness under strict shortness. This works on a relative face, without ambient openness. Coverage, positive exterior weight, and the geometric hypotheses remain explicit. The contraction of a convex face composed with the retraction contracts its admissible exterior. This is the preliminary topological step in §7, not the whole face preparation. Both theorems compile with Lean 4.37.0 / Mathlib 4.37.0. `lake env lean AuditExterior.lean` reports only `propext`, `Classical.choice`, and `Quot.sound` for each.

## Earlier verification (historical)

- `lake build FaceStepBase` — success. The rewritten isolated-vertex transition and the explicit singleton face data are now in a standalone module. `AuditFaceStepBase.lean` reports only the three permitted axioms for both and `exists_affineIsometry_at`.
- `lake build ExteriorRetraction` — success; both theorems audited in `AuditExterior.lean`.
- `lake build SolutionAssembly` — success; all three conditional assembly theorems, including the backward tolerance induction, audited in `AuditAssembly.lean`. Their construction hypothesis remains open.
- `lake env lean Challenge.lean` — success with its expected placeholder warning. `Challenge.lean`, `comparator.json`, `lean-toolchain` and `lake-manifest.json` match the submitted archive byte for byte.
- A full `lake build ExteriorRetraction Solution` was started: 28 project modules built successfully before it was interrupted while the large remaining dependencies were still compiling. No verdict for `Lemma1`, the entire `FaceStep`, or `Solution` is claimed. In particular the four existing construction placeholders remain.

The axiom reports for the eight earlier reductions, thirteen fan lemmas and twenty-two normalization lemmas are in `CHECKED_AXIOMS.txt`. The original `AXIOMS.txt` is retained as a historical report.

## Checking

Use `./verify.sh`. The default build now targets the actual solution instead of only the early support modules. The final axiom audit rejects any axiom outside `propext`, `Classical.choice`, and `Quot.sound`. The challenge placeholder remains intentional and must not occur in the proof dependency closure.
