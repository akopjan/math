module

public import RequestProject.Waists.Main
public import RequestProject.Waists.Ellipsoid
public import RequestProject.Waists.SphereHausdorff

/-!
# Solution

Proofs of the nine waist inequalities stated in `Challenge.lean`:
1. `Waists.sphere_waist` — Waist of the round sphere `𝕊ⁿ` (Memarian, arXiv:0911.3972 based on Klartag)
2. `Waists.sphere_hausdorff_waist` — Explicit lower bound on the unnormalized Hausdorff measure `μH[n - k]` of spherical fibers (motivated by Gromov 2003; Akopyan modification of Klartag's argument)
3. `Waists.gauss_waist` — Gaussian waist inequality (Gromov 2003, Klartag arXiv:1608.04121)
4. `Waists.cube_waist` — Waist of the unit cube (Klartag arXiv:1608.04121)
5. `Waists.ball_waist` — Waist of the Euclidean ball (Akopyan–Karasev, arXiv:1608.06279)
6. `Waists.sphere_ball_waist` — Waist of a spherical ball (Akopyan–Karasev, arXiv:1702.07513)
7. `Waists.hyp_ball_waist` — Waist of a hyperbolic ball (Akopyan–Karasev, arXiv:1702.07513)
8. `Waists.ellipsoid_waist` — Waist of an ellipsoid (Akopyan–Karasev, arXiv:1608.06279, Corollary 1)
9. `Waists.box_waist` — Waist of a box / parallelotope (Akopyan–Karasev, arXiv:1608.06279, Corollary 2)

Plus Theorem 2 of Akopyan–Karasev, arXiv:1608.06279 (`Waists.minkowski_diag_bounds`, see
`RequestProject/Waists/Ellipsoid.lean`).
-/

@[expose] public section


