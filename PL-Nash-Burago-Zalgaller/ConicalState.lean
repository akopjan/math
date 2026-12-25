module

public import FaceStepBase

@[expose] public section

/-! The interface between the preparation (§7) and the strip transition
(§§8–12) of a face which has cofaces. Besides the longitudinal bound (33) it
records the conical form (34) of the exterior maps in a thin tube.

This file only states the data. No existence statement is proved here. -/

noncomputable section
open Set Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

/-- Directions of a face `τ` in the chart of a face `σ` containing it. -/
def Polyhedron.axisDir (X : Polyhedron n) (σ : X.K.faces) (τ : Finset (PL.𝔼 X.m)) :
    Submodule ℝ (PL.𝔼 n) :=
  (affineSpan ℝ (X.chart σ '' (τ : Set (PL.𝔼 X.m)))).direction

/-- `t ∈ τ` is the orthogonal projection of `x ∈ σ` to the plane of `τ`, in
the metric of `σ`. -/
structure Polyhedron.IsFoot (X : Polyhedron n) (σ : X.K.faces) (τ : Finset (PL.𝔼 X.m))
    (t x : PL.𝔼 X.m) : Prop where
  mem_axis : t ∈ simplex τ
  mem_face : x ∈ simplex σ.val
  perp : ∀ w ∈ X.axisDir σ τ, ⟪X.chart σ x-X.chart σ t,w⟫ = 0

/-- Unit direction from `t` to `x` in the chart of `σ`. -/
def Polyhedron.transverseUnit (X : Polyhedron n) (σ : X.K.faces) (t x : PL.𝔼 X.m) : PL.𝔼 n :=
  ‖X.chart σ x-X.chart σ t‖⁻¹ • (X.chart σ x-X.chart σ t)

/-- A prepared face with the conical form (34): with `t` the foot of `x`,
`s = chart τ t` and `r` the distance from `x` to the plane of `τ`,
`F(x) = A(s) + λ r e(s) + r b(s,r) v(s,x-t)`.

The strip `G` is strictly short with margin `gap`, which depends on `λ` and the
state. The angular amplitude must be small relative to this margin (the
amplitude is restored in §11 by a cutoff with bounded logarithmic derivative).
Therefore the user of the structure prescribes a function `amp` of the margin. -/
structure ConicalFaceState (X : Polyhedron n) (st : SkeletonState X N)
    (τ : Finset (PL.𝔼 X.m)) (hτ_face : τ ∈ X.K.faces) (ζ : ℝ) (amp : ℝ → ℝ)
    (tol : ℝ) extends
    PreparedFaceState X st τ hτ_face ζ tol where
  /-- Radius of the tube. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- Speed in the radial direction. -/
  lam : ℝ
  lam_pos : 0 < lam
  lam_lt_one : lam < 1
  lam_near_one : 1-ζ < lam
  /-- Neighbourhood of the admissible set of `τ`, in the chart of `τ`. -/
  base : Set (PL.𝔼 n)
  base_open : IsOpen base
  adm_sub_base : state.extAdm ⟨τ,hτ_face⟩ ⊆ base
  base_sub_dom : base ⊆ state.extDom ⟨τ,hτ_face⟩
  /-- The longitudinal map is smooth, not only `C²`, near the admissible set. -/
  axis_smooth : ContDiffOn ℝ ∞ (state.extMap ⟨τ,hτ_face⟩) base
  /-- The unit normal field `e`. -/
  normal : PL.𝔼 n → PL.𝔼 N
  normal_smooth : ContDiffOn ℝ ∞ normal base
  normal_unit : ∀ s ∈ base, ‖normal s‖ = 1
  normal_perp : ∀ s ∈ base, ∀ w ∈ X.axisDir ⟨τ,hτ_face⟩ τ,
    ⟪normal s,fderiv ℝ (state.extMap ⟨τ,hτ_face⟩) s w⟫ = 0
  /-- Orthonormal frame `b_G` of the complement to the full derivative of
  `G(s,r) = A(s) + λ r e(s)`. -/
  frame : PL.𝔼 n → ℝ → (PL.𝔼 (N-τ.card) →ₗᵢ[ℝ] PL.𝔼 N)
  frame_smooth : ContDiffOn ℝ ∞ (fun z : PL.𝔼 n × ℝ => (frame z.1 z.2).toContinuousLinearMap)
    (base ×ˢ Ioo (-radius) radius)
  frame_perp_normal : ∀ s ∈ base, ∀ r ∈ Ioo (-radius) radius, ∀ h, ⟪frame s r h,normal s⟫ = 0
  frame_perp_axis : ∀ s ∈ base, ∀ r ∈ Ioo (-radius) radius, ∀ h,
    ∀ w ∈ X.axisDir ⟨τ,hτ_face⟩ τ, ⟪frame s r h,
      fderiv ℝ (state.extMap ⟨τ,hτ_face⟩) s w+(lam*r) • fderiv ℝ normal s w⟫ = 0
  /-- Strictness margin of the strip `G`. -/
  gap : ℝ
  gap_pos : 0 < gap
  strip_short : ∀ s ∈ base, ∀ r ∈ Ioo (-radius) radius,
    ∀ w ∈ X.axisDir ⟨τ,hτ_face⟩ τ, ∀ ρ : ℝ,
      ‖fderiv ℝ (state.extMap ⟨τ,hτ_face⟩) s w+(lam*r) • fderiv ℝ normal s w+
        (lam*ρ) • normal s‖^2 ≤ (1-gap)*(‖w‖^2+ρ^2)
  /-- The angular map `v`, a function of the direction of a transverse ray in
  the common realization. One function serves all the cofaces, so that it is
  coherent on their common faces. -/
  angle : PL.𝔼 n → PL.𝔼 X.m → PL.𝔼 (N-τ.card)
  angle_ray : ∀ s u, ∀ c : ℝ, 0 < c → angle s (c • u) = angle s u
  /-- On every coface the angular map is smooth up to the boundary of the
  link, with values and first derivatives at most `amp gap` on unit directions. -/
  angle_smooth : ∀ σ : X.K.faces, τ ⊂ σ.val →
    ∃ (O : Set (PL.𝔼 n × PL.𝔼 n)) (v : PL.𝔼 n × PL.𝔼 n → PL.𝔼 (N-τ.card)),
      IsOpen O ∧ ContDiffOn ℝ ∞ v O ∧
      ∀ t x, X.IsFoot σ τ t x → x ≠ t → X.chart ⟨τ,hτ_face⟩ t ∈ base →
        let z := (X.chart ⟨τ,hτ_face⟩ t,X.transverseUnit σ t x)
        z ∈ O ∧ v z = angle (X.chart ⟨τ,hτ_face⟩ t) (x-t) ∧ ‖v z‖ ≤ amp gap ∧
          ‖fderiv ℝ v z‖ ≤ amp gap
  /-- The angular map separates the transverse rays of all the cofaces. -/
  angle_injective : ∀ σ θ : X.K.faces, τ ⊂ σ.val → τ ⊂ θ.val → ∀ t x y,
    X.IsFoot σ τ t x → X.IsFoot θ τ t y → x ≠ t → y ≠ t →
    X.chart ⟨τ,hτ_face⟩ t ∈ base →
    angle (X.chart ⟨τ,hτ_face⟩ t) (x-t) = angle (X.chart ⟨τ,hτ_face⟩ t) (y-t) →
      ∃ c : ℝ, 0 < c ∧ y-t = c • (x-t)
  /-- The differential fan of the angular map is injective: at a point `x` of two
  cofaces, transverse directions `u`, `w` into these cofaces with equal one-sided
  derivatives of the angle differ by a radial vector. This does not depend on the
  amplitude, which is changed in §11. The fan condition of `state` gives it only at
  admissible points. -/
  angle_fan : ∀ σ θ : X.K.faces, τ ⊂ σ.val → τ ⊂ θ.val → ∀ t x u w,
    x ≠ t → X.chart ⟨τ,hτ_face⟩ t ∈ base →
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Icc (0:ℝ) ε₀, X.IsFoot σ τ t (x+ε • u)) →
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Icc (0:ℝ) ε₀, X.IsFoot θ τ t (x+ε • w)) →
    ∀ d : PL.𝔼 (N-τ.card),
      HasDerivWithinAt (fun ε : ℝ => angle (X.chart ⟨τ,hτ_face⟩ t) (x+ε • u-t)) d (Ici 0) 0 →
      HasDerivWithinAt (fun ε : ℝ => angle (X.chart ⟨τ,hτ_face⟩ t) (x+ε • w-t)) d (Ici 0) 0 →
        ∃ a : ℝ, w-u = a • (x-t)
  /-- Formula (34). -/
  conical : ∀ σ : X.K.faces, τ ⊂ σ.val → ∀ t x, X.IsFoot σ τ t x →
    X.chart ⟨τ,hτ_face⟩ t ∈ base → ‖X.chart σ x-X.chart σ t‖ < radius →
      X.chart σ x ∈ state.extDom σ ∧
      state.extMap σ (X.chart σ x) =
        state.extMap ⟨τ,hτ_face⟩ (X.chart ⟨τ,hτ_face⟩ t)+
        (lam*‖X.chart σ x-X.chart σ t‖) • normal (X.chart ⟨τ,hτ_face⟩ t)+
        ‖X.chart σ x-X.chart σ t‖ •
          frame (X.chart ⟨τ,hτ_face⟩ t) ‖X.chart σ x-X.chart σ t‖
            (angle (X.chart ⟨τ,hτ_face⟩ t) (x-t))
  /-- Marks outside `τ` are strictly inactive in the whole tube. -/
  off_axis_inactive : ∀ σ : X.K.faces, τ ⊂ σ.val → ∀ t x, X.IsFoot σ τ t x →
    X.chart ⟨τ,hτ_face⟩ t ∈ base → ‖X.chart σ x-X.chart σ t‖ < radius →
      ∀ i, (state.marks i).p ∈ simplex σ.val → (state.marks i).p ∉ simplex τ →
        contactDefect X σ (state.extMap σ) (state.marks i) (X.chart σ x) < 0

end PL