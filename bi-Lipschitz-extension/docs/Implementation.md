# Lean implementation plan · v0.1.0

**Scope.** Freeze `Challenge.lean` byte for byte. The only public result is `BiLipschitzExtension.extension`. The source is a subtype. The codomain is the same Euclidean space. The ambient witness is an actual `Homeomorph`. The output bound is chosen before both radii, the set and the map. No assumptions about the image may be introduced. A solution must derive all internal propositions it uses, including openness. Do not use a project axiom, a hole, a black-box deformation or immersion theorem, or an import of Challenge into the proof graph.

## Reading the graph

The root folder is one Lake package. The files present in this checkpoint are the source of truth for existing declarations. `BiLipschitzExtension/Contracts.lean` contains only definitions. In particular `Charts m`, `Fill n` and `Matching n` are explicit propositions, never hypotheses to add to the target. All theorem headers below are **planned** Lean declarations in namespace `BiLipschitzExtension`, with the namespace already open. Each header ends before the proof body. Internal smooth-analysis statements below use additional Mathlib imports. Paths in the graph are relative to `BiLipschitzExtension/` and have the suffix `.lean`. The parent numbers are the minimal logical dependencies. Import `Contracts` wherever needed. Do not import the aggregator inside its own dependencies.

| ID | Owner | Module path | Parents | Output | Proof location |
|---|---|---|---|---|---|
| 00 | phase 1 | Contracts | Mathlib | distance, face and theorem predicates | existing |
| 01 | Sol | Compact/LocalLimit | 00 | localLimit | §2.1 |
| 02 | Sol | Topology/Sperner | 00 | noRetraction | §2.2 final paragraph |
| 03 | Sol | Topology/AffineBlowup | 01 | affineBall | §2.2 energy identity |
| 04 | Sol | Topology/BallImage | 02,03 | ballImage | §2.2 homotopies |
| 05 | Sol | Geometry/Moving | 00 | perturb, paste | §2.3 |
| 06 | Sol | Collar/Dilation | 04,05 | stepCorrection | §3 through (3) |
| 07 | Sol | Collar/Fill | 06 | fill | §3 last two paragraphs |
| 08 | Sol | Charts/Velocity | 09 | velocity | §4.1 |
| 09 | Sol | Charts/Scaled | 00 | field definitions, differentiation estimates | §4 introduction |
| 10 | Sol | Charts/Tangent | 08,09 | tangent | §4.2 |
| 11 | Sol | Charts/Normal | 09 | completeNormal | §4.3 |
| 12 | Sol | Charts/Tiling | 10,11 | regularSkeleton | §4.4 |
| 13 | Sol | Charts/Inverse | 12 | charts | §5.1 first paragraph |
| 14 | Sol | Product/Lift | 13 | lift | §5.1 |
| 15 | Sol | Product/Boxes | 07,14 | filledLift | §5.2 |
| 16 | Sol | Product/Compactify | 04,15 | productCorrection | §5.3 |
| 17 | Sol | Grid/Correction | 05,16 | boundaryCorrection | §6.1 |
| 18 | Sol | Compact/Models | 01,04 | models | §6.2 |
| 19 | Sol | Grid/Gluing | 17,18 | skeleton | §6.3 |
| 20 | Sol | Grid/Approximation | 04,19 | approximation | §6.3 scaling |
| 21 | Sol | Points/Clearance | 00 | clearance | §7 packing and compactness |
| 22 | Sol | Points/Coloring | 00 | color | §7 enumeration |
| 23 | Sol | Points/Matching | 05,21,22 | matching | §7 |
| 24 | Luna | Assembly/Selector | 00 | selector, selectorCoarse | §8 |
| 25 | Luna | Assembly/Distances | 00 | sepImage, pairComp, scaledBudget | §8 |
| 26 | Luna | Assembly/Extension | 20,23,24,25 | assemble | §8 |
| 27 | Luna | ../BiLipschitzExtension, ../Solution | 26 | public imports and frozen theorem | Challenge |

Sol should finish and compile the entire hard subgraph before handoff. Dependencies on later routine files are deliberately excluded. Luna can then perform the short final chaining, locally check the full closure and update the evidence. This plan does not start any workers. If a helper turns out to require substantial new mathematics, resolve it in the hard phase. Avoid a circular dependency between the local compactness lemma and global openness.

## Conventions and public lemma headers

Use `module`, appropriate `public import` statements and `@[expose] public section` for transparent definitions used by clients, followed where appropriate by `noncomputable section`. Open `Set Filter Topology` in the snippets. Use the explicit Euclidean type `E n` in Contracts. Product metrics in Mathlib use the maximum of the two factors with Euclidean norm on each. The manuscript sometimes uses the coordinate maximum inside a factor. Transfer bounds once through
`EuclideanSpace.real_norm_sq_eq`, by bounding one square by the sum and the sum by the number of terms times the largest square. For zero coordinates use `∀ i, ...` and the unique empty vector. All total functions standing for local maps are unrestricted off the named set. Inverses of local maps are used only on certified images.

### 01–04. Compactness and elementary topology

```lean
theorem localLimit {n : ℕ} (H : ℝ) (hH : 1 ≤ H)
    (f : ℕ → E n → E n) (d : ℕ → ℝ)
    (hd : Tendsto d atTop (𝓝 0)) (h0 : ∀ i, f i 0 = 0)
    (hl : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      ∀ x ∈ Metric.closedBall (0 : E n) R, ∀ y ∈ Metric.closedBall (0 : E n) R,
        dist x y / H - d i ≤ dist (f i x) (f i y) ∧
        dist (f i x) (f i y) ≤ H * dist x y + d i) :
    ∃ (φ : ℕ → ℕ) (g : E n → E n), StrictMono φ ∧ BL H univ g ∧
      ∀ R : ℝ, 0 < R → TendstoUniformlyOn (fun i => f (φ i)) g atTop
        (Metric.closedBall 0 R)

theorem noRetraction (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ r : E n → E n, ContinuousOn r (Metric.closedBall 0 1) ∧
      MapsTo r (Metric.closedBall 0 1) (Metric.sphere 0 1) ∧
      EqOn r id (Metric.sphere 0 1)

theorem affineBall {n : ℕ} (x : E n) (s L : ℝ) (hs : 0 < s) (hL : 1 ≤ L)
    (g : E n → E n) (hg : BL L (Metric.closedBall x s) g) :
    ∃ (z : E n) (a : ℝ) (A : E n ≃L[ℝ] E n), 0 < a ∧ dist z x + a < s ∧
      ∀ u ∈ Metric.sphere (0 : E n) 1,
        dist (a⁻¹ • (g (z + a • u) - g z)) (A u) < ‖A u‖ / 2

theorem ballImage (n : ℕ) (hn : 1 ≤ n) : BallImage n
```

For 01 use a countable dense sequence and compactness of a countable product of closed balls with one radius per coordinate. This is a single subsequence extraction via `CompactSpace.tendsto_subseq`. A finite cover and the eventual estimates make the sequence uniformly Cauchy on each compact ball. Take the pointwise complete limits. Use this same statement for the varying-domain blow-ups in 03, extending outside by zero. For 02 one can encode a subdivided simplex as flags of nonempty subsets of its vertex set. Use sorted permutations for maximal flags, deletion of one rank for the incidence count modulo two, and the estimate on diameters in §2.2. Passage to a converging subsequence uses compactness of the closed standard simplex. Work in its zero-sum translate, using a linear isometry from `E n` to the zero-sum hyperplane and rescaling on rays. Do not rely on an unspecified fixed-point theorem.

For 03 use Lebesgue volume of an interior coordinate cube. Before any integration ensure the translated cube and all increments are inside the given ball for the finitely many vectors at issue. Bound differences of integrals by measure of symmetric differences times the common integrand bound. The coordinate strips have thickness at most the step times the relevant vector norm. Normalize by the positive volume. Use the first finitely many rational pairs at once, choosing an increasing dyadic index by induction. A continuous midpoint map fixing zero is additive, hence real linear by density. Injectivity plus equal finite dimensions gives the continuous linear equivalence. For 04 prove the homotopy extension implication by the explicit half-ball/annulus formula in §2.2. Normalize nonzero vectors by inverse norm. To make an ambient homeomorphism from global BL, apply the ball estimate with arbitrary radius larger than L times the desired image distance. Use `Equiv.ofBijective` and the Lipschitz estimates for both directions. This is also valid for product spaces after splitting coordinates by a fixed linear equivalence.

### 05–07. Small maps and holes

```lean
theorem perturb {n : ℕ} (p : E n → E n)
    (hp : ∀ x y, dist (p x) (p y) ≤ dist x y / 2) :
    ∃ T : E n ≃ₜ E n, BL 2 univ T ∧ ∀ x, T x = x + p x

theorem paste {n : ℕ} {ι : Type} (U : ι → Set (E n)) (T : ι → E n ≃ₜ E n)
    (K : ℝ) (hK : 1 ≤ K) (ho : ∀ i, IsOpen (U i))
    (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (ht : ∀ i, BL K univ (T i) ∧ EqOn (T i) id (U i)ᶜ) :
    ∃ V : E n ≃ₜ E n, BL K univ V ∧ (∀ i, EqOn V (T i) (U i)) ∧
      EqOn V id (⋃ i, U i)ᶜ

def dil {n : ℕ} (g : E n → E n) (t : ℝ) (x : E n) := t • g (t⁻¹ • x)

theorem stepCorrection (n : ℕ) (hn : 1 ≤ n) (b L : ℝ)
    (hb : 0 < b) (hb' : b < 1/4) (hL : 1 ≤ L) :
    let σ := b / 100
    let lam := 1 - 25*σ
    ∃ e₀ K A : ℝ, 0 < e₀ ∧ 1 ≤ K ∧ 1 ≤ A ∧
      ∀ (g : E n → E n) (e s t : ℝ), 0 ≤ e → e ≤ e₀ →
        BL L (shell n (1-b) (1+b)) g → Close e (shell n (1-b) (1+b)) g id →
        lam ≤ s → s < t → t ≤ 1 → t/s - 1 ≤ σ/16 →
        ∃ T : E n ≃ₜ E n, BL K univ T ∧ Close (A*e) univ T id ∧
          EqOn T id (shell n (lam-6*σ) (lam+6*σ))ᶜ ∧
          EqOn (T ∘ dil g t) (dil g s) (shell n (lam-σ) (lam+σ))

theorem fill (n : ℕ) (hn : 1 ≤ n) : Fill n
```

Use `ContractingWith` on the complete space for 05. Prove the single-support pasting case also for a map on an open subtype fixing an inner collar, before 06. For 06 work in cube norm coordinates using `EuclideanSpace.equiv`, or decrease the allowed parameter increment by a dimensional constant and increase the partition size when applying Euclidean perturbation estimates. The specified step bound itself follows unchanged by working in cube norm. In particular do not apply the Euclidean contraction bound with an uncontrolled factor of sqrt n. Prove the actual dilation identity before composing. For 07 choose an index for each nonzero radius with powers of the fixed ratio; values on the shared seams are equal. On enlarged intervals the proof only compares at most two adjacent formulas. No global continuity claim based solely on pasting infinitely many closed annuli is valid at the origin; use the relative displacement estimate.
### 08–13. Smooth construction

The following inner interfaces fix which bounds must survive each operation. Use `Mathlib.Analysis.Calculus.ContDiff.Operations`, `Mathlib.Analysis.SpecialFunctions.SmoothTransition`, the interval integral API, matrices or continuous linear maps, and finite-dimensional norm equivalence. The displayed determinant construction can be done over real coordinates, so that the slit condition has a simple pair of real inequalities.

```lean
def allSmooth {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (s : Set X) : Prop :=
  ∀ l : ℕ, ContDiffOn ℝ l f s

theorem velocity (d : ℕ) (j q : Fin d) (hjq : j ≠ q) (K : ℝ) (hK : 1 ≤ K) :
    ∃ U W : E d × ℝ → E d, allSmooth U univ ∧ allSmooth W univ ∧
      (∀ w, Function.Periodic (fun s => U (w,s)) 1 ∧
            Function.Periodic (fun s => W (w,s)) 1) ∧
      (∀ w s, HasDerivAt (fun t => W (w,t)) (U (w,s) - w) s) ∧
      (∀ w, W (w,0) = 0) ∧
      (∀ s, U (EuclideanSpace.single j 1,s) = EuclideanSpace.single j 1) ∧
      (∀ w s, ‖w‖ ≤ K → U (w,s) q = 0 → 0 < U (w,s) j)

abbrev Frame (m : ℕ) := E (m+1) →L[ℝ] E (m+1)
def half (m : ℕ) := {u : E (m+1) | 0 < height u}
def scaled {m : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : E (m+1) → Y) : Prop :=
  allSmooth f (half m) ∧ ∀ l : ℕ, ∃ B : ℝ,
    ∀ u ∈ half m, height u ^ l * ‖iteratedFDeriv ℝ l f u‖ ≤ B

structure Fields (m : ℕ) where
  P : E (m+1) → E (m+1)
  A : E (m+1) → Frame m
  pBound : scaled P
  aBound : scaled A
  lower : ∃ μ : ℝ, 0 < μ ∧ ∀ u ∈ half m, ∀ v, μ * ‖v‖ ≤ ‖A u v‖

variable {m : ℕ}
def jac (F : Fields m) (u : E (m+1)) : Frame m :=
  height u • fderiv ℝ F.P u
def regular (F : Fields m) : Set (E (m+1)) :=
  interior {u | u ∈ half m ∧ jac F u = F.A u}
def column (F : Fields m) (j : Fin (m+1)) (u : E (m+1)) : Prop :=
  jac F u (EuclideanSpace.single j 1) = F.A u (EuclideanSpace.single j 1)
def preserve (F G : Fields m) (e : ℝ) : Prop :=
  Close e (half m) G.P F.P ∧ EqOn G.P F.P (regular F) ∧
    EqOn G.A F.A (regular F) ∧ regular F ⊆ regular G
def strip (m : ℕ) (l h : ℝ) : Set (E (m+1)) :=
  {u | ∃ z : ℤ, l * (2:ℝ)^z < height u ∧ height u < h * (2:ℝ)^z}

theorem tangent (F : Fields m) (j q : Fin (m+1)) (hjq : j ≠ q)
    (l h e : ℝ) (hl : 0 < l) (hlh : l < h) (hh : h < 2*l) (he : 0 < e) :
    ∃ G : Fields m, preserve F G e ∧ (∀ u ∈ strip m l h, column G j u) ∧
      ∀ i, i ≠ j → i ≠ q → ∀ u ∈ half m, column F i u → column G i u

theorem completeNormal (F : Fields m) (q : Fin (m+1))
    (l l' h' h e : ℝ) (hl : 0 < l) (hl' : l < l') (hm : l' < h')
    (hh' : h' < h) (hh : h < 2*l) (he : 0 < e)
    (ht : ∀ i, i ≠ q → ∀ u ∈ strip m l h, column F i u) :
    ∃ (G : Fields m) (r : ℝ), 0 < r ∧ preserve F G e ∧
      ∀ (z a : ℤ) (u : E (m+1)),
        l'*(2:ℝ)^z < height u → height u < h'*(2:ℝ)^z →
        |u q - a*(2:ℝ)^z| < r*(2:ℝ)^z → u ∈ regular G

theorem regularSkeleton (m : ℕ) :
    ∃ (F : Fields m) (c b : ℝ), 0 < c ∧ c < 1/8 ∧ 0 < b ∧
      EqOn F.P invBall (Metric.ball (pole m) b) ∧
      (∀ u ∈ half m, ‖F.P u‖ < 3/4) ∧ halo m c ⊆ regular F

theorem charts (m : ℕ) : Charts m
```

08. Take `Real.smoothTransition` rescaled twice for the plateaus and bumps. Real and imaginary parts of the three directions are $(1,0)$ and $(-1/2,\pm\sqrt3/2)$. Prove the moment identity by summing three terms and using the square of the square root. For the blend, if the convex combination is real, a zero imaginary part forces cancellation between two terms. When the unit loop has negative real part, its imaginary magnitude is at least $\sqrt3/2$ and its negative real magnitude is at most $1/2$. For the constant near one, the real part is $>3/4$ and the imaginary magnitude $<1/4$. These inequalities force positive real part after cancellation. This avoids choosing a branch of the argument in Lean. The mean identity holds for every w, even if coefficients outside the bounded range lose positivity. Integrate each fixed periodic coefficient once. For W use the mean identity and the derivative formula to prove period one, then reduce any argument modulo one by floor.

09. Put `allSmooth` in 09 and have 08 import 09, so implement 09 before 08. In addition to algebra on `scaled`, prove closure for smooth composition on a compact range, on each strip in coordinates u/a. For differentiation use the recurrence for iterated Fréchet derivatives. The scaled derivative of a bounded derivative field follows by Leibniz and the estimates one order higher. Establish inverse bounds as a uniform positive lower factor, not as arbitrary choices of pointwise inverse. Finite dimension upgrades each A to an equivalence. Its inverse field is smooth with bounds on the compact closure of the uniformly bounded, uniformly nonsingular matrices. Periodicity reduces the extra fast argument to compact parameter estimates; differentiate before reducing modulo one.

10. Enlarge the interval (l,h) slightly with ratio still below two, so the scaled supports are disjoint. Equations (5)–(6) use the **same** E. Define E as the derivative difference, then prove its bound termwise. Invert the bracket by solving its two displayed coordinate equations and subtracting their other-column contributions. This avoids a determinant expansion. Choose a fixed sufficiently large integer using both the $O(1/N)$ lower-factor threshold and the displacement budget. For points of an open old regular region, differentiate equality on a neighborhood. A pointwise equation at a single point would be insufficient.

11–12. Use the exact normal derivative formula in §4.3. There is no derivative-smallness requirement on the normal cutoff in the transition. Quantify all widths after the preceding frequency choices. For the first round take l and h around one and the smaller pair around one too, then the last coordinate and a = 1 in completeNormal. For the vertical rounds use the four nested endpoints in §4.4. Enumerate tangential indices with the normal removed, using the last conjunct of tangent as the induction invariant. Track a sum of displacement budgets throughout. On the open pole neighborhood both fields are unchanged. Use the cube-neighborhood definition of halo, losing a dimensional factor when converting from Euclidean width.

13. Bound the normalized second derivative in the radius-1/4 ball using the scaled estimates. Apply the convex mean value estimate to the nonlinear remainder. Either use contraction on the closed-ball subtype, or the results for `ApproximatesLinearOn` below. Decrease the common b to ensure agreement near the pole and increase M to cover all upper and lower factors before passing to Charts.

### 14–16. Product lift and compactification

These headers use local definitions in `Product/Lift.lean`. For convenience use the Euclidean product norm on the z-factor throughout, absorbing the fixed factor in 5.2–5.3. Packing the two types into E of their sum uses coordinate concatenation; it carries the product cube onto the larger coordinate cube and has norm and inverse norm at most two.

```lean
variable {m k : ℕ}
def sd (x y z : ProdE m k) : ℝ :=
  max (dist y.1 z.1 / height x.1) (dist y.2 z.2)
def liftEst (U : Set (ProdE m k)) (H : ProdE m k → ProdE m k)
    (A e b K : ℝ) : Prop :=
  (∀ x ∈ U, sd x x (H x) ≤ A*e) ∧
    ∀ x ∈ U, ∀ y ∈ U, sd x x y < b →
      sd x x y ≤ K*sd x (H x) (H y) ∧ sd x (H x) (H y) ≤ K*sd x x y
def upper (m k : ℕ) := Set.prod (half m) (cube k 1)
def Psi (P : E (m+1) → E (m+1)) (x : ProdE m k) := (P x.1, x.2)
def tubeEnds (m k : ℕ) (ρ : ℝ) : Set (ProdE m k) :=
  {x | x ∈ upper m k ∧ ∃ i, 1-ρ < |x.2 i|}

theorem lift (m k : ℕ) (hc : Charts m) (L ρ : ℝ) (hl : 1 ≤ L)
    (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ (P : E (m+1) → E (m+1)) (c b K A e₀ : ℝ),
      0 < c ∧ c < 1/8 ∧ 0 < b ∧ 1 ≤ K ∧ 1 ≤ A ∧ 0 < e₀ ∧
      EqOn P invBall (Metric.ball (pole m) b) ∧
      ∀ (e : ℝ) (h : ProdE m k → ProdE m k), 0 ≤ e → e ≤ e₀ →
        BL L (cylinder m k 1) h → Close e (cylinder m k 1) h id →
        EqOn h id (ends m k ρ) →
        ∃ H : ProdE m k → ProdE m k,
          let U := Set.prod (halo m c) (cube k 1)
          liftEst U H A e b K ∧ EqOn (Psi P ∘ H) (h ∘ Psi P) U ∧
            EqOn H id (tubeEnds m k ρ)

theorem filledLift (m k : ℕ) (hc : Charts m) (hf : Fill (m+1+k))
    (L ρ : ℝ) (hl : 1 ≤ L) (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ (b K A e₀ τ : ℝ), 0 < b ∧ 1 ≤ K ∧ 1 ≤ A ∧ 0 < e₀ ∧ 0 < τ ∧
      ∀ (e : ℝ) (h : ProdE m k → ProdE m k), 0 ≤ e → e ≤ e₀ →
        BL L (cylinder m k 1) h → Close e (cylinder m k 1) h id →
        EqOn h id (ends m k ρ) →
        ∃ H : ProdE m k → ProdE m k, MapsTo H (upper m k) (upper m k) ∧
          liftEst (upper m k) H A e b K ∧ EqOn H id (tubeEnds m k τ) ∧
          EqOn (Psi invBall ∘ H) (h ∘ Psi invBall)
            (Set.prod (Metric.ball (pole m) b) (cube k 1))

theorem productCorrection (m k : ℕ) : ProductCorrection m k
```

14. Use `Classical.choose` on the preimages in Charts. Prove uniqueness in that chart via the lower inequality before choosing. The image of a nearby input is in the **same** closed normalized ball by the small displacement estimate, so EqOn yields the comparison without a continuity-of-choice hypothesis.

15. Define a total map on the enlarged collars by copying the lift for interior z and the identity outside. Use width 2b first and restrict to b before the close-pair proof. Prove every half-space point has a tile via `exists_mem_Ico_zpow` and integer floors. For `k = 0` the existential end condition is empty. A box is selected only after proving all possible values agree on the common boundary. Use a positive uniform width near the pole to obtain the last EqOn clause, shrinking b after the displacement bound to control the output too.

16. Use the same involution twice. Prove (10) by squaring norms and expanding inner products, then positivity. Establish (11) in both directions, quantitative control of the inverse chart and the end-collar argument. Rebase only the output metric in liftEst. Transfer global BL on the product to a homeomorphism by the coordinate equivalence and ballImage in dimension m + 1 + k. No assumption of a global inverse of the lift is needed.
### 17–20. The finite and infinite inductions

```lean
theorem boundaryCorrection (n : ℕ) (hn : 2 ≤ n) : BoundaryCorrection n
theorem models (n : ℕ) (hn : 2 ≤ n) : Models n
theorem skeleton (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : k ≤ n) : OnSkeleton n k
theorem approximation (n : ℕ) (hn : 2 ≤ n) : Approximation n
```

17. A subface is obtained by fixing any subset of the varying coordinates at their lower or upper endpoint. Use finite subsets of the finite set of faces of a translated unit cube. Prove the induction simultaneously for every downward-closed subcollection with a fixed dimension cutoff, and uniform output constants, applying to a boundary at the end. Transport the product result via permutations, translation and two positive scales. If j is the number of varying coordinates then m = n − j − 1 and k = j. Record all equalities on the actual open tubes. The recurrence for residuals uses the inverse of the accumulated correction on the left and appends each new correction on the right. Handle the empty boundary by the identity with any width at most the input width.

18. If there is no threshold, use counterexamples at most 1/(i+1), subtract the central image, and invoke localLimit. The lower inequality in the limit and ballImage ensure that the model is a global homeomorphism. In particular there is no need to extend a partial map while constructing the models.

19. Prove the elementary close-face lemma separately by clipping each coordinate. For references to a face with a point in its tube, extract a witness and then use the close-face lemma to prove each choice gives the same value. Prove OnSkeleton directly by induction on k, choosing the previous width, constants and threshold first. The parameter e must still be universally quantified below a fixed threshold before choosing the additive error threshold. At each successor take the minimum of the model threshold, the induction threshold for e, and the far-pair threshold. This avoids an implicit dependence on the models chosen at later stages.

20. The top skeleton covers E by integer floors. Instantiate e with half the available threshold. For d positive rescale by d/d₀, proving the new two inequalities by multiplying through positive denominators. For d zero use ballImage directly. Enlarge the constants to at least one. Do not use the existence of any eventual extension here.

### 21–23. Moving points

```lean
def onSeg {n : ℕ} (x y : E n) (t : ℝ) := (1-t) • x + t • y

theorem clearance (n : ℕ) (hn : 2 ≤ n) (B : ℝ) (hB : 1 ≤ B) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧
      ∀ (q : E n) (Z : Finset (E n)), ‖q‖ ≤ B → 1/25 ≤ ‖q‖ →
        (∀ z ∈ Z, ‖z‖ ≤ B+1 ∧ 1/25 ≤ ‖z‖ ∧ 1/25 ≤ dist z q) →
        (∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → 1/25 ≤ dist z w) →
        ∃ v : E n, ‖v‖ ≤ B ∧ ∀ z ∈ Z, ∀ t ∈ Set.Icc (0:ℝ) 1,
          ξ ≤ dist z (onSeg 0 v t) ∧ ξ ≤ dist z (onSeg v q t)

theorem color (n : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ N : ℕ, ∀ (ι : Type) (a : ι → E n), Sep (9/10) a →
      ∃ c : ι → Fin N, ∀ i j, i ≠ j → c i = c j → 2*(B+1) < dist (a i) (a j)

theorem matching (n : ℕ) (hn : 2 ≤ n) : Matching n
```

21. For compactness, replace a finset of cardinality j by coordinates indexed by Fin j. Use the packing bound first. A contradiction sequence with no uniform clearance can be restricted to constant j, then a converging subsequence. One vertex avoiding the finitely many limiting lines gives a uniform positive margin for all sufficiently late configurations by the segment bound, including both endpoints of each segment. This proves precisely the uniform statement. For j = 0 use the zero vertex and margin one. Use a nonempty open set avoiding each closed line in succession. Since n ≥ 2, a perpendicular or just a linearly independent direction can be chosen.

22. Encode the indices injectively in ℕ using the union over integer-radius balls. Build the color assignment on initial segments of those codes, leaving unoccupied stages unchanged. At a new code choose the least color not used at adjacent smaller codes. Bound the finite forbidden set via the packing lemma from §7. Alternatively, place packing in a separate `Points/Packing.lean` imported by 21 and 22. The two tasks share the elementary counting argument, not the clearance conclusion.

23. Choose the auxiliary separated sources before using any paths. A color-class map is obtained from paste on disjoint open balls. The number of steps is fixed for both segments, permitting identical iteration lengths even for shorter paths. Before each color prove by induction the current image of every starting index equals its prescribed source or target according to whether that index has been treated. Every different index's endpoints are fixed throughout. Conjugation by positive scaling gives Matching in the stated order of quantifiers.

## Luna handoff

The remaining declarations use the established API only. Work within `namespace BiLipschitzExtension` with the following local variables.

```lean
variable {n : ℕ} {S : Set (E n)} {r R H A D J : ℝ}

theorem selector (hR : 0 < R) (cover : ∀ x : E n, ∃ s : S, dist x s.val ≤ R) :
    ∃ π : E n → S, (∀ s : S, π s.val = s) ∧ ∀ x, dist x (π x).val ≤ R

theorem selectorCoarse (hH : 1 ≤ H) (hR : 0 < R)
    (π : E n → S) (hp : ∀ x, dist x (π x).val ≤ R) (f : S → E n)
    (hf : ∀ x y, Pair H f x y) : Coarse H (2*H*R) (f ∘ π)

theorem sepImage {ι : Type} {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (a : ι → X) (g : X → Y) (hs : Sep r a)
    (hg : ∀ x y, Pair H g x y) (hH : 1 ≤ H) : Sep (r/H) (g ∘ a)

theorem pairComp {X Y Z : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    (f : X → Y) (g : Y → Z) (x y : X) (hf : Pair H f x y)
    (hg : Pair J g (f x) (f y)) (hH : 1 ≤ H) (hJ : 1 ≤ J) :
    Pair (H*J) (g ∘ f) x y

theorem scaledBudget (hr : 0 < r) (hR : 0 < R) (hH : 1 ≤ H) (hJ : 1 ≤ J)
    (hA : 1 ≤ A) (hd : R/r ≤ D) :
    A * (2*H*R) ≤ (2*A*H*max J H*D) * (r / max J H)

theorem assemble (n : ℕ) (ha : Approximation n) (hm : Matching n)
    (H D : ℝ) (hH : 1 ≤ H) (hD : 0 < D) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ r R : ℝ, 0 < r → 0 < R → R/r ≤ D →
      ∀ S : Set (E n), Sep r (fun x : S => x) →
        (∀ x : E n, ∃ s : S, dist x s.val ≤ R) →
      ∀ f : S → E n, (∀ x y, Pair H f x y) →
      ∃ F : E n ≃ₜ E n, (∀ s : S, F s.val = f s) ∧ ∀ x y, Pair C F x y
```

24. Choose cover witnesses by classical choice. Override by the actual subtype constructor when x belongs to S. Use `Subtype.ext` and the zero self-distance. Prove the two triangle inequalities for projected points first. The lower estimate is immediate after dividing by H and using $2R/H≤2HR$.

25. Use `div_le_iff₀`, positivity, `mul_le_mul_of_nonneg_left` and rearrangement by `ring`. In sepImage use both sides only as needed. For the two families instantiate it once with the inclusion as a, and once with the identity on S as a. The inclusion has exactly the subtype distance.

26. Get J,A from ha and K from hm at M = 2 A H max(J,H) D **before** introducing r,R,S,f. Use C = J*K. Instantiate the two results, using scaledBudget and the common separation r/max(J,H). Use `P.trans T` for postcomposition by the matching homeomorphism T. Its action on s is the pointwise equality supplied by hm. The pair estimates reduce to pairComp.

27. Add `public import BiLipschitzExtension.Assembly.Extension` to `BiLipschitzExtension.lean` and import this aggregator from Solution. Copy the exact Challenge theorem header including its full type. The intended proof body is

```lean
  exact BiLipschitzExtension.assemble n (BiLipschitzExtension.approximation n hn) (BiLipschitzExtension.matching n hn) H D hH hD
```

`Sep` and `Pair` unfold definitionally. If elaboration needs help, unfold those predicates in a local copy of the derived result. Never edit the target.

## Mathlib source map and release gates

The following are source-level leads checked in the pinned checkout. The 29 header types and their supporting definitions were elaborated by `scripts/check_signatures.py`. That test also checks that the conclusion of assemble matches the exact Challenge conclusion by definitional equality. It proves none of the proposed lemmas and makes no claim that every import is minimal.

| Purpose | File under Mathlib/ | Identifiers to inspect |
|---|---|---|
| coordinates | Analysis/InnerProductSpace/PiL2.lean | EuclideanSpace.single, EuclideanSpace.equiv, EuclideanSpace.finAddEquivProd, EuclideanSpace.real_norm_sq_eq |
| dyadic scales | Algebra/Order/Archimedean/Basic.lean | exists_mem_Ico_zpow, exists_mem_Ioc_zpow |
| subsequences | Topology/Sequences.lean | IsCompact.tendsto_subseq, CompactSpace.tendsto_subseq |
| covers | Topology/MetricSpace/Pseudo/Basic.lean | Metric.finite_cover_balls_of_compact |
| inverse estimates | Analysis/Calculus/InverseFunctionTheorem/ApproximatesLinearOn.lean | ApproximatesLinearOn.injOn, ApproximatesLinearOn.surjOn_closedBall_of_nonlinearRightInverse |
| derivative estimates | Analysis/Calculus/MeanValue.lean | Convex.norm_image_sub_le_of_norm_fderiv_le |
| smooth steps | Analysis/SpecialFunctions/SmoothTransition.lean | Real.smoothTransition.contDiff, Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos |
| bounds of all orders | Analysis/Calculus/ContDiff/Defs.lean | ContDiffOn.continuousOn_iteratedFDerivWithin, ContDiffOn.fderiv_of_isOpen |
| contraction | Topology/MetricSpace/Contracting.lean | ContractingWith.fixedPoint_isFixedPt, ContractingWith.fixedPoint_unique |
| open map to equivalence | Topology/Homeomorph/Defs.lean | Equiv.toHomeomorphOfContinuousOpen |

Read the source statements and run `#check` in an external scratch module before relying on specialized argument order. Use the elementary energy argument in 03, retaining the no-retraction proof even if a stronger library theorem becomes available. The API does not presume the existence of a Mathlib theorem for that fact.

At the Sol milestone, build through BiLipschitzExtension.Grid.Approximation and BiLipschitzExtension.Points.Matching individually. Check `#print axioms` for both in a temporary importer. The Sol checkpoint must contain their actual Lean proofs. At the Luna milestone, build both root modules and separately inspect `#print axioms BiLipschitzExtension.extension` importing only Solution. Check every source file for placeholders or extra axioms, with the single permitted exception in Challenge. Run the local Comparator entry point described in the README. A matching theorem name, a successful build of an empty module or passing only metadata checks does not certify the proof. Record exact failures if any, then archive sources and evidence without .lake or external dependencies.
