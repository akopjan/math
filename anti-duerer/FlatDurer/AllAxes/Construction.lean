module

public import FlatDurer.AllAxes.ConstructionDefs
public import FlatDurer.AllAxes.Interfaces
public import FlatDurer.AllAxes.Proof_polarFace_injective
public import FlatDurer.AllAxes.Proof_ax_isFace_cells
public import FlatDurer.AllAxes.Proof_ax_isFace_apex
public import FlatDurer.AllAxes.Proof_ax_polar_strict
public import FlatDurer.AllAxes.Proof_ax_cell_z
public import FlatDurer.AllAxes.Proof_ax_cover
public import FlatDurer.AllAxes.Proof_ax_extreme
public import FlatDurer.AllAxes.Proof_ax_adjacent
public import FlatDurer.AllAxes.Proof_ax_cell_inj
public import FlatDurer.AllAxes.Proof_ax_protected_final

public section

/-!
# AllAxes: the explicit polyhedron for every flattening axis

Parameters `h = 2⁻⁹⁰`, `N = 2⁹¹` (`N h = 2`),
`δ = h³`, gain `γ = 2⁻⁷⁰⁰⁰⁰`.

* lattice points `latPt i j = sig (h i) (h j)` on the unit sphere, `|i|, |j| ≤ N`;
* for each lattice square `(i, j)`, `-N ≤ i, j < N`, the centre point
  `cenPt i j = (1 - δ) · sig (h (i + ½)) (h (j + ½))`, slightly inside the sphere;
* four cells per square: cell `(i, j, k)` is the template placed affinely on the triangle
  (centre, corner `k`, corner `k+1`) with heights `γ` times the (unnormalized) outward normal;
* four apexes `sig (±3) 0`, `sig 0 (±3)` and the south pole.

Faces: all template faces of all cells, the apex fans over the four sides of the square, and the
eight polar faces through the south pole.
-/

namespace FlatDurer
namespace AllAxes

open Set

theorem polarFace_injective : Function.Injective polarFace := by
  apply polarFace_injective_proof <;> assumption

/-! ## Construction obligations -/

/-- §4.2–4.3: every template face of every cell is a strict face of `axSolid` (coarse plane functions
`α_D + θ α_Q` with margin `h³/4`, template strict convexity, margin lemma with `γ = 2⁻⁷⁰⁰⁰⁰`). -/
theorem ax_isFace_cells : ∀ x ∈ cellIdx, ∀ f ∈ templateFaces,
    IsFace axSolid (genCellFaceSet (cellPoint x) f) := by
  apply ax_isFace_cells_proof <;> assumption

/-- §4.2: the apex faces are strict faces (circle through the apex and the two side points). -/
theorem ax_isFace_apex : ∀ F ∈ apexFaces, IsFace axSolid F := by
  apply ax_isFace_apex_proof <;> assumption

/-- §4.2: the polar faces are strict faces with the explicit normals `polarNrm`. -/
theorem ax_polar_strict (i : Fin 8) :
    polarFace i ⊆ axSolid ∧ (polarFace i).card = 3 ∧
      (∀ p ∈ polarFace i, inner ℝ (polarNrm i) p = 6) ∧
      (∀ p ∈ axSolid, p ∉ polarFace i → inner ℝ (polarNrm i) p < 6) := by
  apply ax_polar_strict_proof <;> assumption

/-- Every cell point lies strictly above the tangent plane at the south pole. -/
theorem ax_cell_z : ∀ x ∈ cellIdx, ∀ t, t < 71 → -1 < cellPoint x t 2 := by
  apply ax_cell_z_proof <;> assumption

/-- §4.5: covering of the octagon by the projected cell and apex faces (stacked template triangulations
of the projected coarse triangles, fans at the projected centre points, apex fans). -/
theorem ax_cover : ∀ w : E3, w 2 = 0 → (∀ i : Fin 8, inner ℝ (polarNrm i) w ≤ 6) →
    ∃ F ∈ cellFacesAll ∪ apexFaces, ∃ μ : E3 → ℝ, (∀ p ∈ F, 0 ≤ μ p) ∧ ∑ p ∈ F, μ p = 1 ∧
      ∑ p ∈ F, μ p • proj p = w := by
  apply ax_cover_proof <;> assumption

/-- §4.6: every point is extreme (unit sphere points by strict convexity of the ball, centre and
template points as unique maximizers of sums of three face functionals). -/
theorem ax_extreme : ∀ p ∈ axSolid, p ∈ (convexHull ℝ (axSolid : Set E3)).extremePoints ℝ := by
  apply ax_extreme_proof <;> assumption

/-- §7: the faces are connected through shared edges. -/
theorem ax_adjacent : ∀ A ∈ axFaces, ∀ B ∈ axFaces,
    Relation.ReflTransGen (fun X Y => X ∈ axFaces ∧ Y ∈ axFaces ∧ ShareEdge X Y) A B := by
  apply ax_adjacent_proof <;> assumption

/-- Injectivity of the template placement in each cell. -/
theorem ax_cell_inj (x : CellIdx) (hx : x ∈ cellIdx) :
    ∀ i, i < 71 → ∀ j, j < 71 → cellPoint x i = cellPoint x j → i = j := by
  apply ax_cell_inj_proof <;> assumption

open Classical in
/-- §6: the protected region of an axis: ten cells (the star of a lattice vertex and of an adjacent
centre point), fewer than twenty coarse edges, each in at most two faces, every squeezed cell a good
cell map. -/
theorem ax_protected {u : E3} (hu : ‖u‖ = 1) :
    ∃ X : Fin 10 → CellIdx, (∀ k, X k ∈ cellIdx) ∧
      (∀ k l, k ≠ l → Disjoint (genCellFaces (cellPoint (X k))) (genCellFaces (cellPoint (X l)))) ∧
      (∃ T ∈ axFaces, ∀ k, T ∉ genCellFaces (cellPoint (X k))) ∧
      (∀ s : ℝ, 0 < s → s ≤ 1 → ∀ k, GoodCellMap ((squeezeLin u s).comp (cellL (X k))) εA τA) ∧
      ∃ E : Finset (Finset E3), E.card < 2 * 10 ∧
        (∀ k, ∀ A ∈ genCellFaces (cellPoint (X k)), ∀ B ∈ axFaces,
          B ∉ genCellFaces (cellPoint (X k)) → ∀ p q, p ≠ q → p ∈ A → q ∈ A → p ∈ B → q ∈ B →
          ({p, q} : Finset E3) ∈ E) ∧
        (∀ e ∈ E, (axFaces.filter fun T => e ⊆ T).card ≤ 2) := by
  apply ax_protected_proof <;> assumption

theorem polar_not_cell {F : Finset E3} (hF : F ∈ cellFacesAll ∪ apexFaces) : southPole ∉ F := by
  classical
  intro hs
  rcases Finset.mem_union.1 hF with hF | hF
  · obtain ⟨x, hx, hFx⟩ := Finset.mem_biUnion.1 hF
    simp only [genCellFaces, List.mem_toFinset, List.mem_map] at hFx
    obtain ⟨f, hf, rfl⟩ := hFx
    have hrows : f.1 < 71 ∧ f.2.1 < 71 ∧ f.2.2 < 71 := by
      have := templateFaces_rows f hf; exact this
    simp only [genCellFaceSet, Finset.mem_insert, Finset.mem_singleton] at hs
    have hz : ∀ t, t < 71 → cellPoint x t ≠ southPole := fun t ht h => by
      have := ax_cell_z x hx t ht
      rw [h] at this; simp [southPole] at this
    rcases hs with h | h | h
    · exact hz _ hrows.1 h.symm
    · exact hz _ hrows.2.1 h.symm
    · exact hz _ hrows.2.2 h.symm
  · have hz : ∀ i j : ℤ, latPt i j ≠ southPole := by
      intro i j h
      have := congrArg (fun v : E3 => 1 + v 2) h
      simp only [latPt] at this
      rw [sig_two] at this
      simp [southPole] at this
      have := one_add_sq_pos (hh * i) (hh * j)
      linarith [div_pos two_pos this]
    have hapex : ∀ a ∈ ({apexE, apexN, apexW, apexS} : Finset E3), a ≠ southPole := by
      intro a ha h
      have := congrArg (fun v : E3 => v 2) h
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [apexE, apexN, apexW, apexS, sig, southPole] at this <;>
        norm_num at this
    unfold apexFaces at hF
    simp only [Finset.mem_union, Finset.mem_image] at hF
    rcases hF with ((⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs <;>
      rcases hs with h | h | h <;>
      first
        | exact hz _ _ h.symm
        | exact hapex _ (by simp) h.symm

theorem ax_faces_strict : StrictFaces axSolid axFaces axNrm axOff := by
  classical
  have isF : ∀ F ∈ axFaces, IsFace axSolid F := by
    intro F hF
    unfold axFaces at hF
    rcases Finset.mem_union.1 hF with hF | hF
    · rcases Finset.mem_union.1 hF with hF | hF
      · obtain ⟨x, hx, hFx⟩ := Finset.mem_biUnion.1 hF
        simp only [genCellFaces, List.mem_toFinset, List.mem_map] at hFx
        obtain ⟨f, hf, rfl⟩ := hFx
        exact ax_isFace_cells x hx f hf
      · exact ax_isFace_apex F hF
    · obtain ⟨i, rfl⟩ := polarFaces_mem.1 hF
      obtain ⟨h1, h2, h3, h4⟩ := ax_polar_strict i
      exact ⟨h1, h2, polarNrm i, 6, h3, h4⟩
  refine ⟨fun F hF => (isF F hF).1, fun F hF => (isF F hF).2.1, ?_, ?_⟩
  · intro F hF p hp
    by_cases h : ∃ i, polarFace i = F
    · simp only [axNrm, axOff, dif_pos h]
      have := (ax_polar_strict (Classical.choose h)).2.2.1
      rw [Classical.choose_spec h] at this
      exact this p hp
    · simp only [axNrm, axOff, dif_neg h, dif_pos (isF F hF)]
      exact (Classical.choose_spec (Classical.choose_spec (isF F hF).2.2)).1 p hp
  · intro F hF p hp hpF
    by_cases h : ∃ i, polarFace i = F
    · simp only [axNrm, axOff, dif_pos h]
      have := (ax_polar_strict (Classical.choose h)).2.2.2
      rw [Classical.choose_spec h] at this
      exact this p hp hpF
    · simp only [axNrm, axOff, dif_neg h, dif_pos (isF F hF)]
      exact (Classical.choose_spec (Classical.choose_spec (isF F hF).2.2)).2 p hp hpF


theorem ax_HV : ∀ y, (∀ F ∈ axFaces, inner ℝ (axNrm F) y ≤ axOff F) →
    y ∈ convexHull ℝ (axSolid : Set E3) := by
  classical
  have hpol : ∀ i : Fin 8, axNrm (polarFace i) = polarNrm i ∧ axOff (polarFace i) = 6 := by
    intro i
    have h : ∃ j, polarFace j = polarFace i := ⟨i, rfl⟩
    refine ⟨?_, by simp only [axOff, dif_pos h]⟩
    simp only [axNrm, dif_pos h]
    -- the chosen index names the same face; both normals define the same half-space only up to
    -- scaling in general, so we use injectivity of `polarFace`
    have hinj : Function.Injective polarFace := polarFace_injective
    rw [hinj (Classical.choose_spec h)]
  have hSF := ax_faces_strict
  rw [axFaces_split] at hSF ⊢
  intro y hy
  refine pencil_HV hSF southPole_mem ?_ ?_ ?_ ?_ ?_ y hy
  · intro F hF
    obtain ⟨i, rfl⟩ := polarFaces_mem.1 hF
    fin_cases i <;> simp [polarFace]
  · intro F hF; exact polar_not_cell hF
  · intro p hp hps
    unfold axSolid at hp
    rcases Finset.mem_union.1 hp with hp | hp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hps
      all_goals simp [apexE, apexN, apexW, apexS, sig]; norm_num
    · obtain ⟨⟨x, t⟩, hxt, rfl⟩ := Finset.mem_image.1 hp
      rw [Finset.mem_product, Finset.mem_range] at hxt
      exact ax_cell_z x hxt.1 t hxt.2
  · intro y' hy'
    apply ax_cone
    intro i
    have := hy' (polarFace i) (polarFaces_mem.2 ⟨i, rfl⟩)
    rwa [(hpol i).1, (hpol i).2] at this
  · intro w hw hwF
    apply ax_cover w hw
    intro i
    have := hwF (polarFace i) (polarFaces_mem.2 ⟨i, rfl⟩)
    rwa [(hpol i).1, (hpol i).2] at this

theorem axSolid_isTriangulatedPolytope : IsTriangulatedPolytope axSolid := by
  have hSF := ax_faces_strict
  refine isTriangulatedPolytope_of_strict hSF ax_HV ax_extreme
    (y₀ := ((axSolid.card : ℝ)⁻¹) • ∑ p ∈ axSolid, p) ?_
  intro F hF
  exact inner_centroid_lt (hSF.sub F hF) (hSF.on F hF) (hSF.lt F hF) (exists_off_face (hSF.card F hF))

theorem faces_axSolid : faces axSolid = axFaces :=
  faces_eq_of_strict ax_faces_strict ax_HV axFaces_nonempty

theorem axFaces_card : ∀ T ∈ axFaces, T.card = 3 := ax_faces_strict.card

end AllAxes
