# References and provenance

Prepared by Arseniy Akopyan.

The bibliography separates the original conjecture, earlier results on nonconvex
polyhedra, background on edge unfoldings, the formalized local obstruction used
by this project, and recent smaller examples. Matching entries are provided in
`references.bib`.

## Conjecture and earlier results

1. **Nikolay Dolbilin.** Problem A.4, B.1, in the problem collection for
   *Rigidity and polyhedral combinatorics*, American Institute of Mathematics
   workshop, Palo Alto, California, 3–7 December 2007, p. 4.
   [Problem collection](https://aimath.org/WWN/polyhedralcomb/polyhedralcomb.pdf#page=4);
   [original workshop announcement](https://aimath.org/ARCC/workshops/polyhedralcomb.html).
   BibTeX key: `Dolbilin2007`.

   In his contribution, Dolbilin dates his proposal to 2006. For a convex
   polyhedron, he defines the minimum number of nonoverlapping components in an
   edge unfolding and asks whether these minima are unbounded. He also proposes
   the alternative that their supremum is either 1 or infinity. The locator in
   the document is section A.4, under “B. Point 1.” Thus 2006 is the stated
   proposal date; 2007 is the date of this primary written record.

2. **A. A. Glazyrin and A. S. Tarasov.** “Anti-Dürer conjecture for non-convex
   polyhedra.” *Russian Mathematical Surveys* **64**(3) (2009), 573–574.
   [DOI: 10.1070/RM2009v064n03ABEH004623](https://doi.org/10.1070/RM2009v064n03ABEH004623);
   [publisher record](https://www.mathnet.ru/eng/rm9295).
   BibTeX key: `GlazyrinTarasov2009`.

   They prove that the minimum number of components is unbounded for
   **nonconvex polyhedra with convex faces**. This is the nonconvex analogue of
   Dolbilin's conjecture. The theorem formalized in the present project concerns
   convex polyhedra; it does not follow from this earlier result.

3. **A. S. Tarasov.** “Polyhedra with no natural unfoldings.”
   *Russian Mathematical Surveys* **54**(3) (1999), 656–657.
   [DOI: 10.1070/rm1999v054n03ABEH000171](https://doi.org/10.1070/rm1999v054n03ABEH000171);
   [publisher record](https://www.mathnet.ru/eng/rm171).
   BibTeX key: `Tarasov1999`.

   Constructs a nonconvex polyhedral sphere with convex faces that has no
   nonoverlapping edge unfolding into one connected polygon. This precedes the
   unbounded-component result of Glazyrin and Tarasov.

## Background and related positive results

4. **G. C. Shephard.** “Convex polytopes with convex nets.”
   *Mathematical Proceedings of the Cambridge Philosophical Society*
   **78**(3) (1975), 389–403.
   [DOI: 10.1017/S0305004100051860](https://doi.org/10.1017/S0305004100051860).
   BibTeX key: `Shephard1975`.

   A classical source on nets of convex polyhedra. The publication year is 1975;
   the publisher's later online date refers to digitization.

5. **Erik D. Demaine and Joseph O'Rourke.**
   *Geometric Folding Algorithms: Linkages, Origami, Polyhedra*.
   Cambridge University Press, 2007. ISBN 978-0-521-85757-4.
   [DOI: 10.1017/CBO9780511735172](https://doi.org/10.1017/CBO9780511735172).
   BibTeX key: `DemaineORourke2007`.

   General background on unfolding. Chapter 21 introduces Dürer's problem and
   specifies the usual requirements: one simply connected piece, cuts along
   polyhedron edges, and no overlap. The print edition is from 2007; the digital
   edition appeared in 2010.

6. **Mohammad Ghomi.** “Affine unfoldings of convex polyhedra.”
   *Geometry & Topology* **18**(5) (2014), 3055–3090.
   [DOI: 10.2140/gt.2014.18.3055](https://doi.org/10.2140/gt.2014.18.3055);
   [publisher PDF](https://msp.org/gt/2014/18-5/gt-v18-n5-p09-s.pdf).
   BibTeX key: `Ghomi2014`.

   Proves that every convex polyhedron admits a nonoverlapping edge unfolding
   after a suitable affine transformation. Consequently an obstruction for a
   fixed realization must depend on its geometry.

7. **Joseph O'Rourke.** “Edge-Unfolding Nearly Flat Convex Caps.”
   In *34th International Symposium on Computational Geometry (SoCG 2018)*,
   LIPIcs **99** (2018), 64:1–64:14.
   [DOI: 10.4230/LIPIcs.SoCG.2018.64](https://doi.org/10.4230/LIPIcs.SoCG.2018.64);
   [publisher record](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SoCG.2018.64).
   BibTeX key: `ORourke2018`.

   Proves unfoldability for sufficiently flat **acutely triangulated** convex
   caps, with a flatness bound depending on the acuteness gap. This hypothesis
   matters when comparing the theorem with a cap obstruction.

## Formal proof dependency

8. **Robert D. Barish.**
   *Durer-Counterexample-Lean4: convex polyhedra with no edge unfolding*.
   Lean 4 source repository, 2026, commit
   `132dd0d232c418237538c28371c514cc646e8d7a` (13 December 2026).
   [Pinned repository](https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4/tree/132dd0d232c418237538c28371c514cc646e8d7a).
   BibTeX key: `Barish2026`.

   This project reuses Barish's formalization of the local obstruction: the
   71-vertex, 137-face template, its exact geometric certificates, and its
   propositional refutation checked within Lean. These are substantive proof
   dependencies. The present extension adds the replication, convex realization,
   and component-counting argument that gives arbitrarily large lower bounds
   for the number of sheets. The citation identifies source code at an exact
   revision; it does not assert journal publication or independent human review.

## Recent smaller examples

9. **Erik D. Demaine.**
   *Ununfoldable Convex Polyhedra: More Counterexamples to Dürer's Conjecture*.
   Source repository, 2026, commit
   `4b8b13921afae12db4207e5b34499f81e5137086` (14 December 2026).
   [Pinned repository](https://github.com/edemaine/ununfoldable-convex/tree/4b8b13921afae12db4207e5b34499f81e5137086);
   [collected Lean statements](https://github.com/edemaine/ununfoldable-convex/blob/4b8b13921afae12db4207e5b34499f81e5137086/lean/Durer/ChallengeResults.lean).
   BibTeX key: `Demaine2026`.

   The source contains Lean proofs of rational convex counterexamples with
   70 vertices and 136 triangular facets, and with 70 vertices and 78 polygonal
   facets. It also contains a 28-vertex, 51-triangle cap used in a 104-vertex
   tetrahedral construction, and an 87-vertex lens construction. Demaine credits
   Shiota and Kamata's two-strong/two-weak tetrahedral arrangement in the
   development of the 70-vertex examples; the cap templates and the cited Lean
   proofs are Demaine's. These counts describe particular examples, not a
   proved global minimum. We rebuilt the minimal 68-module dependency closure
   of the 70-vertex, 136-facet result under Lean 4.35.0-rc2, without changing
   its proof sources, and use it for the case requiring more than one sheet.
   The other examples are cited from the pinned repository. The amplification
   for arbitrarily many sheets still uses Barish's 71-vertex template; no
   transfer of the smaller cap to new affine placements is assumed.

10. **Takumi Shiota and Tonan Kamata.**
    *Convex Ununfoldable Polyhedra*. Version 1.0.0, 9 December 2026.
    [DOI: 10.5281/zenodo.25008386](https://doi.org/10.5281/zenodo.25008386);
    [pinned repository](https://github.com/ShiotaTakumi/ConvexUnunfoldablePolyhedra/tree/9450967b8894a325ae76c7277ba2c26eb90b8aa8);
    [whole-solid proof](https://github.com/ShiotaTakumi/ConvexUnunfoldablePolyhedra/blob/9450967b8894a325ae76c7277ba2c26eb90b8aa8/docs/vertex70-faces88-whole.md).
    BibTeX key: `ShiotaKamata2026`.

    The authors give a computer-assisted proof for one rational convex
    polyhedron with 70 vertices and 88 polygonal facets, at the fixed height
    factor $2^{-528}$. Exact rational convexity checks, interval overlap checks,
    and exhaustive counting of spanning trees form the proof. Their repository
    explicitly distinguishes this result from its other proof drafts and does
    not use Lean. The construction reuses two cap templates from Demaine's
    repository. No claim of minimality or stability under further squeezing
    follows from this fixed-realization result.

## Earlier small nonconvex examples

11. **Marshall Bern, Erik D. Demaine, David Eppstein, Eric Kuo,
    Andrea Mantler, and Jack Snoeyink.**
    “Ununfoldable Polyhedra with Convex Faces.”
    *Computational Geometry: Theory and Applications* **24**(2) (2003), 51–62.
    [DOI: 10.1016/S0925-7721(02)00091-3](https://doi.org/10.1016/S0925-7721(02)00091-3);
    [author record](https://erikdemaine.org/papers/Ununfoldable/);
    [author PDF](https://erikdemaine.org/papers/Ununfoldable/paper.pdf).
    BibTeX key: `BernEtAl2003`.

    Constructs nonconvex polyhedra with no edge unfolding, including one
    with 24 convex faces and another with 36 triangular faces. Convexity of
    each face does not imply convexity of the enclosed solid.

12. **Hugo A. Akitaya, Erik D. Demaine, David Eppstein,
    Tomohiro Tachi, and Ryuhei Uehara.**
    “Ununfoldable polyhedra with 6 vertices or 6 faces.”
    *Computational Geometry: Theory and Applications* **103** (2022), 101857.
    [DOI: 10.1016/j.comgeo.2021.101857](https://doi.org/10.1016/j.comgeo.2021.101857);
    [author record](https://erikdemaine.org/papers/MinimalUnunfoldable_CGTA/);
    [2019 preliminary author PDF](https://erikdemaine.org/papers/MinimalUnunfoldable_JCDCGGG2019/paper.pdf).
    BibTeX key: `AkitayaEtAl2022`.

    The examples have six vertices and seven faces, or seven vertices and
    six faces. They are geometrically nonconvex and include concave faces.
    The paper's topological convexity condition concerns the graph of the
    surface. The six-vertex result therefore does not reduce the bounds for
    convex polyhedra in this project.

The preparation credit above does not replace the authorship of the cited
mathematics or the reused formal proof. Barish's pinned source supplies the
local certificate used in the amplification, and Demaine's pinned source
supplies the 70-vertex case. Shiota and Kamata's work supplies construction
provenance and a separate computer-assisted result. The earlier papers provide
the historical and geometric context.
