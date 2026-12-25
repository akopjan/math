module

public import MathlibImports
public import Contact
public import Slope
public import WaveSlope
public import Folding

@[expose] public section

noncomputable section

namespace PL

open scoped BigOperators

/-!
## 1. Coordinates `(u, v, z)` and the quadratic form `Q` (§2)
-/

section FlatCoordinates

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The quadratic form `Q(u, v, z) = 4 ⟨u, v⟩ - ‖z‖²` from §2 of the manuscript. -/
def flatQ (u v : E) (z : F) : ℝ :=
  4 * inner ℝ u v - ‖z‖ ^ 2

/-- Identity relating Euclidean distance deficit to `flatQ` under the coordinate
change `x = T⁻¹ u + T v`, `y = T⁻¹ u - T v`, `w = z` when `T` is self-adjoint. -/
theorem flat_coord_identity
    (T Tinv : E →ₗ[ℝ] E)
    (hT_symm : ∀ a b : E, inner ℝ (T a) b = inner ℝ a (T b))
    (hT_inv : ∀ a : E, T (Tinv a) = a)
    (u v : E) (z : F) :
    ‖Tinv u + T v‖ ^ 2 - (‖Tinv u - T v‖ ^ 2 + ‖z‖ ^ 2) = flatQ u v z := by
  have hcross : inner ℝ (Tinv u) (T v) = inner ℝ u v := by
    rw [← hT_symm (Tinv u) v, hT_inv u]
  rw [norm_add_sq_real, norm_sub_sq_real, hcross]
  dsimp [flatQ]
  ring

/-- Null graph condition `2 (B + Bᵀ) = Zᵀ Z` implies `flatQ u (B u) (Z u) = 0`. -/
theorem null_graph_flatQ
    (B : E →ₗ[ℝ] E) (Z : E →ₗ[ℝ] F)
    (hnull : ∀ u : E, 4 * inner ℝ u (B u) = ‖Z u‖ ^ 2)
    (u : E) : flatQ u (B u) (Z u) = 0 := by
  simp [flatQ, hnull u]

/-- Shortness on graph differences: `Q(u₁ - u₂, v₁ - v₂, z₁ - z₂) ≥ 0`
is equivalent to `‖y₁ - y₂‖² + ‖z₁ - z₂‖² ≤ ‖x₁ - x₂‖²`. -/
theorem flat_short_iff_flatQ_nonneg
    (T Tinv : E →ₗ[ℝ] E)
    (hT_symm : ∀ a b : E, inner ℝ (T a) b = inner ℝ a (T b))
    (hT_inv : ∀ a : E, T (Tinv a) = a)
    (u₁ v₁ u₂ v₂ : E) (z₁ z₂ : F) :
    ‖Tinv u₁ - T v₁ - (Tinv u₂ - T v₂)‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 ≤
      ‖Tinv u₁ + T v₁ - (Tinv u₂ + T v₂)‖ ^ 2 ↔
    0 ≤ flatQ (u₁ - u₂) (v₁ - v₂) (z₁ - z₂) := by
  have h1 : Tinv u₁ + T v₁ - (Tinv u₂ + T v₂) = Tinv (u₁ - u₂) + T (v₁ - v₂) := by
    simp only [map_sub]; abel
  have h2 : Tinv u₁ - T v₁ - (Tinv u₂ - T v₂) = Tinv (u₁ - u₂) - T (v₁ - v₂) := by
    simp only [map_sub]; abel
  rw [h1, h2]
  have hid := flat_coord_identity T Tinv hT_symm hT_inv (u₁ - u₂) (v₁ - v₂) (z₁ - z₂)
  constructor <;> intro h <;> linarith

end FlatCoordinates

/-!
## 2. Single-point correction (Brehm's extension step, §3)
-/

section SinglePointCorrection

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a ray segment `(1 - t) p + t b` (`0 ≤ t ≤ 1`) from `p` to an exit point `b`
with `‖P b - q‖ = ‖b - p‖`, the radial replacement `P' = (1 - t) q + t P b`
preserves exact distance to `p` and equals `q` at `t = 0`, `P b` at `t = 1`. -/
theorem brehm_ray_exact (p b : E) (q Pb : F)
    (hbd : ‖Pb - q‖ = ‖b - p‖) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let x := (1 - t) • p + t • b
    let Px := (1 - t) • q + t • Pb
    ‖Px - q‖ = ‖x - p‖ := by
  intro x Px
  have hx : x - p = t • (b - p) := by dsimp [x]; module
  have hPx : Px - q = t • (Pb - q) := by dsimp [Px]; module
  rw [hx, hPx, norm_smul, norm_smul, Real.norm_of_nonneg ht0, hbd]

/-- If `P` is `1`-Lipschitz on a domain containing `b` and `b'` with
`‖P b - q‖ = ‖b - p‖` and `‖P b' - q‖ = ‖b' - p‖`, then the Brehm ray
replacement preserves exact distance between any two points on the cone
segment from `p` to `[b, b']` when `P` is isometric on `[b, b']`. -/
theorem brehm_cone_polar_exact
    {E' F' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    (p b b' : E') (q Pb Pb' : F')
    (h1 : ‖Pb - q‖ = ‖b - p‖) (h2 : ‖Pb' - q‖ = ‖b' - p‖)
    (h12 : ‖Pb - Pb'‖ = ‖b - b'‖)
    (t t' : ℝ) :
    ‖((1 - t) • q + t • Pb) - ((1 - t') • q + t' • Pb')‖ =
    ‖((1 - t) • p + t • b) - ((1 - t') • p + t' • b')‖ := by
  have hinner : inner ℝ (Pb - q) (Pb' - q) = inner ℝ (b - p) (b' - p) := by
    have hp1 : ‖(Pb - q) - (Pb' - q)‖ ^ 2 = ‖Pb - q‖ ^ 2 - 2 * inner ℝ (Pb - q) (Pb' - q) + ‖Pb' - q‖ ^ 2 :=
      norm_sub_sq_real _ _
    have hp2 : ‖(b - p) - (b' - p)‖ ^ 2 = ‖b - p‖ ^ 2 - 2 * inner ℝ (b - p) (b' - p) + ‖b' - p‖ ^ 2 :=
      norm_sub_sq_real _ _
    have hsub1 : (Pb - q) - (Pb' - q) = Pb - Pb' := by abel
    have hsub2 : (b - p) - (b' - p) = b - b' := by abel
    rw [hsub1, h12, h1, h2] at hp1
    rw [hsub2] at hp2
    linarith
  have hsq : ‖((1 - t) • q + t • Pb) - ((1 - t') • q + t' • Pb')‖ ^ 2 =
      ‖((1 - t) • p + t • b) - ((1 - t') • p + t' • b')‖ ^ 2 := by
    have hlhs : ((1 - t) • q + t • Pb) - ((1 - t') • q + t' • Pb') = t • (Pb - q) - t' • (Pb' - q) := by
      module
    have hrhs : ((1 - t) • p + t • b) - ((1 - t') • p + t' • b') = t • (b - p) - t' • (b' - p) := by
      module
    rw [hlhs, hrhs, norm_sub_sq_real, norm_sub_sq_real,
      norm_smul, norm_smul, norm_smul, norm_smul,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      h1, h2, hinner]
  nlinarith [norm_nonneg (((1 - t) • q + t • Pb) - ((1 - t') • q + t' • Pb')),
    norm_nonneg (((1 - t) • p + t • b) - ((1 - t') • p + t' • b'))]

end SinglePointCorrection

end PL
