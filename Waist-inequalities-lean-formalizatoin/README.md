# Waist Inequalities in Lean 4

A *waist inequality* states that for every continuous map $f : X \to \mathbb{R}^k$, there exists a fiber $f^{-1}(y)$ whose size (measured by tubular neighborhood volume, lower Minkowski content, or Hausdorff measure) is bounded from below.
This project formalizes nine waist inequalities: for the round sphere (both the sharp tubular neighborhood inequality and an explicit positive lower bound on the unnormalized $(n-k)$-dimensional Hausdorff measure $\mu_H[n-k]$ of a fiber), Gaussian space, the unit cube, balls in Euclidean, spherical, and hyperbolic spaces, ellipsoids, and boxes/parallelotopes.

## Main Results and Formulations

The project formalizes nine headline waist inequalities, stated in [`Challenge.lean`](Challenge.lean) and proved in [`Solution.lean`](Solution.lean) (namespace `Waists`). The definitions use standard Euclidean space `E n := EuclideanSpace ℝ (Fin n)`, round unit sphere `S n := sphere (0 : E (n + 1)) 1`, and lower Minkowski content `minkowski`.

| Theorem | Space $X$ | Fiber size lower bound | Reference |
|---|---|---|---|
| `sphere_waist` | Round sphere $\mathbb{S}^n$ | Equator $\mathbb{S}^{n-k}$ (volume of every $t$-neighborhood) | M. Gromov (2003); Y. Memarian (arXiv:0911.3972) based on Klartag |
| `sphere_hausdorff_waist` | Round sphere $\mathbb{S}^n$ | $\frac{1}{12 \cdot 4^n \cdot 3^k}$ (unnormalized $(n-k)$-dim Hausdorff measure $\mu_H[n-k]$) | Explicit positive bound (motivated by Gromov 2003); Akopyan modification of Klartag |
| `gauss_waist` | Gaussian space $(\mathbb{R}^n, \gamma_n)$ | $\mathbb{R}^{n-k}$ (Gaussian measure of every $t$-neighborhood) | M. Gromov (2003); B. Klartag (arXiv:1608.04121) |
| `cube_waist` | Open unit cube $(0,1)^n$ | $1$ (Minkowski content) | B. Klartag (arXiv:1608.04121) |
| `ball_waist` | Euclidean ball $B^n(R) \subset \mathbb{R}^n$ | $\mathrm{vol} B^{n-k}(R)$ in $\mathbb{R}^{n-k}$ | A. Akopyan, R. Karasev (arXiv:1608.06279) |
| `sphere_ball_waist` | Spherical ball of radius $R < \pi$ in $\mathbb{S}^n$ | $\mathrm{vol} B^{n-k}(R)$ in $\mathbb{S}^{n-k}$ | A. Akopyan, R. Karasev (arXiv:1702.07513) |
| `hyp_ball_waist` | Hyperbolic ball of radius $R$ in $\mathbb{H}^n$ | $\mathrm{vol} B^{n-k}(R)$ in $\mathbb{H}^{n-k}$ | A. Akopyan, R. Karasev (arXiv:1702.07513) |
| `ellipsoid_waist` | Ellipsoid with semi-axes $a_1 \le \dots \le a_n$ | $a_1 \cdots a_{n-k} \mathrm{vol} B^{n-k}(1)$ | A. Akopyan, R. Karasev (arXiv:1608.06279, Corollary 1) |
| `box_waist` | Box $(0, a_1) \times \dots \times (0, a_n)$ | $a_1 \cdots a_{n-k}$ | A. Akopyan, R. Karasev (arXiv:1608.06279, Corollary 2) |

---

### 1. Waist of the Round Sphere (`sphere_waist`)

**Theorem** (M. Gromov, 2003; Y. Memarian, 2009, based on Klartag):
For every continuous map $f : \mathbb{S}^n \to \mathbb{R}^k$ ($k \le n$), there exists a fiber $f^{-1}(y)$ whose $t$-neighborhood has spherical volume at least that of the $t$-neighborhood of the equator $\mathbb{S}^{n-k} \subset \mathbb{S}^n$ for all $t > 0$:
$$\mathrm{vol}_{\mathbb{S}^n}(U_t(f^{-1}(y))) \ge \mathrm{vol}_{\mathbb{S}^n}(U_t(\mathbb{S}^{n-k})).$$

```lean
theorem sphere_waist {n k : ℕ} (hk : k ≤ n) (f : S n → E k) (hf : Continuous f) :
    ∃ y, ∀ t > 0, sphereVol n (nbhd angle (equator n k) t) ≤ sphereVol n (nbhd angle (f ⁻¹' {y}) t)
```

---

### 2. Explicit Unnormalized Hausdorff-Measure Lower Bound on the Sphere (`sphere_hausdorff_waist`)

**Theorem** (Akopyan modification of Klartag's argument; motivated by Gromov, 2003):
For every continuous map $f : \mathbb{S}^n \to \mathbb{R}^k$ ($1 \le k \le n$), there exists a fiber whose unnormalized $(n-k)$-dimensional Hausdorff measure $\mu_H[n-k]$ (in the chordal metric induced from $\mathbb{R}^{n+1}$) is bounded below by the explicit positive constant:
$$\mu_H[n-k](f^{-1}(y)) \ge \frac{1}{12 \cdot 4^n \cdot 3^k}.$$

> [!NOTE]
> 1. **Normalization and metric:** Here `μH[d]` (`MeasureTheory.Measure.hausdorffMeasure d`) is Mathlib's *unnormalized* $d$-dimensional Hausdorff measure, defined directly from coverings via $\sum_i (\mathrm{diam}\, U_i)^d$ without the unit-ball normalization factor $\omega_d / 2^d = \mathrm{vol}(B^d(1/2))$ (for example, in dimension $d = 2$, conventionally normalized Hausdorff measure is $\frac{\pi}{4}\,\mu_H[2]$). Thus, for the conventionally normalized Hausdorff measure $\mathcal{H}^{n-k}_{\mathrm{norm}} = \frac{\omega_{n-k}}{2^{n-k}}\,\mu_H[n-k]$, the theorem yields the explicit positive lower bound $\frac{\omega_{n-k} / 2^{n-k}}{12 \cdot 4^n \cdot 3^k}$. Moreover, since the geodesic distance on $\mathbb{S}^n$ is at least the Euclidean chordal distance, the geodesic Hausdorff measure is at least as large.
> 2. **Gromov's conjecture:** Gromov (2003, §1.2) conjectured the sharp lower bound $\mathrm{vol}(\mathbb{S}^{n-k})$ for the Hausdorff measure of fibers. The sharp constant remains open for $1 < k < n$; the theorem formalized here establishes an explicit positive lower bound independent of $f$, without claiming to achieve Gromov's conjectured sharp constant.

```lean
theorem sphere_hausdorff_waist {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (f : S n → E k)
    (hf : Continuous f) :
    ∃ y, ((12 : ℝ≥0∞) * 4 ^ n * 3 ^ k)⁻¹ ≤ μH[((n - k : ℕ) : ℝ)] (f ⁻¹' {y})
```

---

### 3. Gaussian Waist Inequality (`gauss_waist`)

**Theorem** (M. Gromov, 2003; B. Klartag, 2017):
For every continuous map $f : \mathbb{R}^n \to \mathbb{R}^k$ ($k \le n$), there exists a fiber $f^{-1}(y)$ such that for all $t > 0$, its $t$-neighborhood has Gaussian measure at least that of the centered ball $B^k(t) \subset \mathbb{R}^k$:
$$\gamma_n(U_t(f^{-1}(y))) \ge \gamma_k(B^k(t)).$$

```lean
theorem gauss_waist {n k : ℕ} (hk : k ≤ n) (f : E n → E k) (hf : Continuous f) :
    ∃ y, ∀ t > 0, gauss k (closedBall 0 t) ≤ gauss n (nbhd dist (f ⁻¹' {y}) t)
```

---

### 4. Waist of the Unit Cube (`cube_waist`)

**Theorem** (B. Klartag, 2017, confirming Guth's conjecture):
For every map $f : \mathbb{R}^n \to \mathbb{R}^k$ continuous on the open unit cube $(0,1)^n$ ($k \le n$), there exists a fiber whose lower Minkowski content inside $(0,1)^n$ is at least $1$:
$$\mathcal{M}_*^k((0,1)^n \cap f^{-1}(y)) \ge 1.$$

```lean
theorem cube_waist {n k : ℕ} (hk : k ≤ n) (f : E n → E k) (hf : ContinuousOn f (cube n)) :
    ∃ y, 1 ≤ minkowski volume dist k (cube n ∩ f ⁻¹' {y})
```

---

### 5. Waist of the Euclidean Ball (`ball_waist`)

**Theorem** (A. Akopyan, R. Karasev, 2016, arXiv:1608.06279):
For every closed ball $B^n(c, R) \subset \mathbb{R}^n$ and any map $f : \mathbb{R}^n \to \mathbb{R}^k$ continuous on $B^n(c, R)$ ($k \le n$), there exists a fiber whose lower Minkowski content is at least the volume of an equatorial $(n-k)$-ball:
$$\mathcal{M}_*^k(B^n(c, R) \cap f^{-1}(y)) \ge \mathrm{vol} B^{n-k}(R).$$

```lean
theorem ball_waist {n k : ℕ} (hk : k ≤ n) (c : E n) (R : ℝ) (f : E n → E k)
    (hf : ContinuousOn f (closedBall c R)) :
    ∃ y, volume (closedBall (0 : E (n - k)) R) ≤ minkowski volume dist k (closedBall c R ∩ f ⁻¹' {y})
```

---

### 6. Waist of a Spherical Ball (`sphere_ball_waist`)

**Theorem** (A. Akopyan, R. Karasev, 2017, arXiv:1702.07513):
For every spherical cap $B_{\mathbb{S}^n}(c, R)$ of radius $R < \pi$ on $\mathbb{S}^n$ and any map $f : \mathbb{S}^n \to \mathbb{R}^k$ continuous on the cap ($k < n$), there exists a fiber whose lower Minkowski content is at least the volume of an equatorial cap $B_{\mathbb{S}^{n-k}}(R)$:
$$\mathcal{M}_*^k(B_{\mathbb{S}^n}(c, R) \cap f^{-1}(y)) \ge \mathrm{vol}_{\mathbb{S}^{n-k}}(B_{\mathbb{S}^{n-k}}(R)).$$

```lean
theorem sphere_ball_waist {n k : ℕ} (hk : k < n) (c : S n) (c' : S (n - k)) {R : ℝ} (hR : R < Real.pi)
    (f : S n → E k) (hf : ContinuousOn f (cap c R)) :
    ∃ y, sphereVol (n - k) (cap c' R) ≤ minkowski (sphereVol n) angle k (cap c R ∩ f ⁻¹' {y})
```

---

### 7. Waist of a Hyperbolic Ball (`hyp_ball_waist`)

**Theorem** (A. Akopyan, R. Karasev, 2017, arXiv:1702.07513):
For every closed hyperbolic ball $B_{\mathbb{H}^n}(R) \subset \mathbb{H}^n$ (Poincaré model) and any map $f : \mathbb{R}^n \to \mathbb{R}^k$ continuous on the ball ($k < n$), there exists a fiber whose lower Minkowski content is at least the volume of a hyperbolic ball $B_{\mathbb{H}^{n-k}}(R)$:
$$\mathcal{M}_*^k(B_{\mathbb{H}^n}(R) \cap f^{-1}(y)) \ge \mathrm{vol}_{\mathbb{H}^{n-k}}(B_{\mathbb{H}^{n-k}}(R)).$$

```lean
theorem hyp_ball_waist {n k : ℕ} (hk : k < n) (R : ℝ) (f : E n → E k) (hf : ContinuousOn f (hypBall n R)) :
    ∃ y, hypVol (n - k) (hypBall (n - k) R) ≤ minkowski (hypVol n) hypDist k (hypBall n R ∩ f ⁻¹' {y})
```

---

### 8. Waist of an Ellipsoid (`ellipsoid_waist`)

**Theorem** (A. Akopyan, R. Karasev, 2016, arXiv:1608.06279, Corollary 1):
For an ellipsoid $\mathcal{E} = \{x \in \mathbb{R}^n \mid \sum_{i=1}^n (x_i / a_i)^2 \le 1\}$ with semi-axes $0 < a_1 \le \dots \le a_n$ and any map $f : \mathbb{R}^n \to \mathbb{R}^k$ continuous on $\mathcal{E}$ ($k < n$), there exists a fiber whose lower Minkowski content is bounded below by the volume of an equatorial slice scaled by the smallest $n-k$ semi-axes:
$$\mathcal{M}_*^k(\mathcal{E} \cap f^{-1}(y)) \ge a_1 \cdots a_{n-k} \mathrm{vol} B^{n-k}(1).$$

```lean
theorem ellipsoid_waist {n k : ℕ} (hk : k < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hmono : Monotone a) (f : E n → E k) (hf : ContinuousOn f {x | ∑ i, (x i / a i) ^ 2 ≤ 1}) :
    ∃ y, ENNReal.ofReal (∏ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < n - k), a i) *
        volume (closedBall (0 : E (n - k)) 1) ≤
      minkowski volume dist k ({x | ∑ i, (x i / a i) ^ 2 ≤ 1} ∩ f ⁻¹' {y})
```

---

### 9. Waist of a Box / Parallelotope (`box_waist`)

**Theorem** (A. Akopyan, R. Karasev, 2016, arXiv:1608.06279, Corollary 2):
For a box $\mathcal{B} = (0, a_1) \times \dots \times (0, a_n)$ with side lengths $0 < a_1 \le \dots \le a_n$ and any map $f : \mathbb{R}^n \to \mathbb{R}^k$ continuous on $\mathcal{B}$ ($k < n$), there exists a fiber whose lower Minkowski content inside $\mathcal{B}$ is bounded below by the product of the smallest $n-k$ side lengths:
$$\mathcal{M}_*^k(\mathcal{B} \cap f^{-1}(y)) \ge a_1 \cdots a_{n-k}.$$

```lean
theorem box_waist {n k : ℕ} (hk : k < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hmono : Monotone a) (f : E n → E k) (hf : ContinuousOn f {x | ∀ i, 0 < x i ∧ x i < a i}) :
    ∃ y, ENNReal.ofReal (∏ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < n - k), a i) ≤
      minkowski volume dist k ({x | ∀ i, 0 < x i ∧ x i < a i} ∩ f ⁻¹' {y})
```

---

### Key Technical Tool: Diagonal Operators and Minkowski Content

`RequestProject/Waists/Ellipsoid.lean` formalizes Theorem 2 of Akopyan–Karasev (arXiv:1608.06279):
* **`minkowski_diag_bounds`**: Behavior of lower Minkowski content under a diagonal operator $\mathrm{diag}(a_1, \dots, a_n)$ ($0 < a_1 \le \dots \le a_n$). For any Borel set $X \subset \mathbb{R}^n$ and $A = \mathrm{diag}(a)$,
  $$\mathcal{M}_*^k(AX) \ge a_1 \cdots a_{n-k} \mathcal{M}_*^k(X).$$
  From this general bound, both `ellipsoid_waist` (from `ball_waist`) and `box_waist` (from `cube_waist`) follow as immediate corollaries.

## Verification with Comparator

* **`Challenge.lean`** — Self-contained statement module importing only Mathlib. Contains definitions and the nine headline theorems with `sorry` for verification by Comparator.
* **`Solution.lean`** — Imports and exports the complete formal proofs.
* **`comparator.json`** — Configuration for [Comparator](https://github.com/leanprover/comparator), which mechanically verifies that `Solution.lean` proves the exact declarations stated in `Challenge.lean` using only classical axioms (`propext`, `Classical.choice`, `Quot.sound`).
* **`formalization.yaml`** — Metadata conforming to the Palomar registry and mathlib-initiative standard.

All nine theorems are completely proved. Checking `#print axioms` verifies that they depend only on the standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`.

## Building the Project

```sh
lake build
```
builds `RequestProject` and `Solution` — completely `sorry`-free with no warnings.

To build the challenge declarations:
```sh
lake build Challenge
```
(reports 9 intentional `sorry` warnings, as expected for Comparator).

## Documentation

* `docs/FORMALIZATION.md` — Detailed correspondence with arXiv:0911.3972, corrections to the literature, and proof architecture;
* `docs/SIN_CONCAVITY_GAP.md` — Analysis of the paper's $\sin$-concavity argument and why center selection was reformulated;
* `docs/BALL_WAIST.md`, `docs/HAUSDORFF_FIBER.md` — Ball waist inequalities (arXiv:1702.07513) and fiber Hausdorff measures.

## Acknowledgments

The formalization was prepared by Arseniy Akopyan with assistance of Aristotle.
