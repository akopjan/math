module

public import FlatDurer.AllAxes.Stereo
public import FlatDurer.RobustDefs

public section

/-!
# AllAxes: robust witnesses, general cells, good cell maps

* `edgeScoreR δ par x`, `hubWitnessR δ par`: the first-order witnesses of `Blueprint.lean` with every
  term made worse by `δ · κ_z · ‖e‖₁ ‖d_z‖₁`.  With `δ = 0` they reduce to the exact tests
  (`edgeScore`, and the two determinant inequalities equivalent to `hubWitness`).
  Every inequality clause of the certificate stays valid at `δ = 2⁻⁷³`; we use `δR = 2⁻⁷⁴`.
* `cellPt o L t = o + L (tVec t)`: the template placed by an arbitrary affine map; its faces
  `genCellFaces` and the hinge predicate `HingedGen` generalize `cellFaceSet`, `HingedCellEdge`.
* `GoodCellMap L ε τ₀`: the footprint `L e₁, L e₂` is a similarity up to relative error `ε`, the
  height-and-shear vector `L e₃` is shorter than `τ₀` times the footprint scale, and the
  orientation is positive.  Squeezed cells of the all-axes polyhedron are good cell maps.
-/

namespace FlatDurer
namespace AllAxes

-- The robust witness definitions (`l1`, `δR`, `edgeScoreR`, `hubSign`, `hubSelChildren`, `hubSel`,
-- `hubE1`, `hubE2`, `hubWitnessR`) live in the shared file `FlatDurer/RobustDefs.lean`.

/-! ## General cells -/

/-- Template row `t` as a vector of `ℝ³`: plane position and height. -/
@[expose] noncomputable def tVec (t : ℕ) : E3 :=
  !₂[((tP t).1 : ℝ), ((tP t).2 : ℝ), ((tZ t : ℚ) : ℝ)]

/-- Template row `t` placed by the affine map `y ↦ o + L y`. -/
@[expose] noncomputable def cellPt (o : E3) (L : E3 →ₗ[ℝ] E3) (t : ℕ) : E3 := o + L (tVec t)

open Classical in
/-- The face of a general cell with template triple `f`. -/
@[expose] noncomputable def genCellFaceSet (q : ℕ → E3) (f : ℕ × ℕ × ℕ) : Finset E3 :=
  {q f.1, q f.2.1, q f.2.2}

open Classical in
/-- The 137 faces of a general cell. -/
@[expose] noncomputable def genCellFaces (q : ℕ → E3) : Finset (Finset E3) :=
  (templateFaces.map (genCellFaceSet q)).toFinset

/-- The two faces of a general cell on the template edge `u v` are hinged. -/
@[expose] def HingedGen (q : ℕ → E3) (φ : Finset E3 → E3 → E2) (u v : ℕ) : Prop :=
  ∀ f ∈ templateFaces, ∀ g ∈ templateFaces, f ≠ g → tmem u f → tmem v f → tmem u g → tmem v g →
    Hinged φ (genCellFaceSet q f) (genCellFaceSet q g)

/-- Two triangles share an edge. -/
@[expose] def ShareEdge (A B : Finset E3) : Prop :=
  ∃ p q, p ≠ q ∧ p ∈ A ∧ q ∈ A ∧ p ∈ B ∧ q ∈ B

/-- Cross product in `E3`. -/
@[expose] noncomputable def crossE (a b : E3) : E3 :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Determinant of three vectors. -/
@[expose] noncomputable def det3 (a b c : E3) : ℝ := inner ℝ (crossE a b) c

/-- Standard basis vectors. -/
@[expose] noncomputable def ee (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- A good placement of the template: similarity up to `ε` on the footprint, short third column,
positive orientation. -/
@[expose] def GoodCellMap (L : E3 →ₗ[ℝ] E3) (ε τ₀ : ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧
    |inner ℝ (L (ee 0)) (L (ee 0)) - σ ^ 2| ≤ ε * σ ^ 2 ∧
    |inner ℝ (L (ee 1)) (L (ee 1)) - σ ^ 2| ≤ ε * σ ^ 2 ∧
    |inner ℝ (L (ee 0)) (L (ee 1))| ≤ ε * σ ^ 2 ∧
    ‖L (ee 2)‖ ≤ τ₀ * σ ∧
    0 < det3 (L (ee 0)) (L (ee 1)) (L (ee 2))

/-- Footprint tolerance of the robust analysis. -/
@[expose, irreducible] noncomputable def εA : ℝ := (1 / 2 : ℝ) ^ 80

/-- Height tolerance of the robust analysis. -/
@[expose, irreducible] noncomputable def τA : ℝ := (1 / 2 : ℝ) ^ 65536

theorem cellPt_comp (F : E3 →ₗ[ℝ] E3) (o : E3) (L : E3 →ₗ[ℝ] E3) (t : ℕ) :
    F (cellPt o L t) = cellPt (F o) (F.comp L) t := by
  simp [cellPt]

open Classical in
theorem genCellFaces_image (F : E3 ≃ₗ[ℝ] E3) (q : ℕ → E3) :
    (genCellFaces q).image (fun T => T.image F) = genCellFaces (fun t => F (q t)) := by
  ext T
  simp only [genCellFaces, Finset.mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨T', ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨f, hf, ?_⟩
    simp [genCellFaceSet, Finset.image_insert]
  · rintro ⟨f, hf, rfl⟩
    refine ⟨genCellFaceSet q f, ⟨f, hf, rfl⟩, ?_⟩
    simp [genCellFaceSet, Finset.image_insert]

end AllAxes
end FlatDurer
