module

public import FlatDurer.Blueprint
public import Mathlib.Analysis.InnerProductSpace.Adjoint

public section

/-!
# AllAxes: squeezes and invertible linear maps

* `squeeze u s` is linear; for a unit vector `u`, `squeeze u a ∘ squeeze u b = squeeze u (a * b)`,
  so for `s ≠ 0` it is a linear equivalence (`squeezeEquiv`).
* Faces, `faces`, and `IsTriangulatedPolytope` are transported by every linear equivalence of `E3`.
  Consequently `squeezed S u s` is a triangulated polytope with faces the images of the faces of `S`.
-/

namespace FlatDurer
namespace AllAxes

open Set

theorem squeeze_add (u : E3) (s : ℝ) (x y : E3) :
    squeeze u s (x + y) = squeeze u s x + squeeze u s y := by
  simp only [squeeze, inner_add_right, mul_add, add_smul]
  abel

theorem squeeze_smul (u : E3) (s c : ℝ) (x : E3) :
    squeeze u s (c • x) = c • squeeze u s x := by
  simp only [squeeze, real_inner_smul_right, smul_sub, smul_smul]
  congr 2
  ring

/-- The squeeze as a linear map. -/
@[expose] noncomputable def squeezeLin (u : E3) (s : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun := squeeze u s
  map_add' := squeeze_add u s
  map_smul' c x := squeeze_smul u s c x

@[simp] theorem squeezeLin_apply (u : E3) (s : ℝ) (x : E3) : squeezeLin u s x = squeeze u s x := rfl

theorem squeeze_one (u : E3) (x : E3) : squeeze u 1 x = x := by
  simp [squeeze]

theorem squeeze_comp {u : E3} (hu : ‖u‖ = 1) (a b : ℝ) (x : E3) :
    squeeze u a (squeeze u b x) = squeeze u (a * b) x := by
  have huu : inner ℝ u u = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  simp only [squeeze, inner_sub_right, real_inner_smul_right, huu, mul_one]
  rw [sub_sub, ← add_smul]
  congr 2
  ring

theorem squeeze_neg (u : E3) (s : ℝ) : squeeze (-u) s = squeeze u s := by
  funext x
  simp [squeeze, inner_neg_left, smul_neg]

/-- For a unit vector `u` and `s ≠ 0` the squeeze is a linear equivalence. -/
@[expose] noncomputable def squeezeEquiv {u : E3} (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) :
    E3 ≃ₗ[ℝ] E3 :=
  { squeezeLin u s with
    invFun := squeeze u s⁻¹
    left_inv := fun x => by
      show squeeze u s⁻¹ (squeeze u s x) = x
      rw [squeeze_comp hu, inv_mul_cancel₀ hs, squeeze_one]
    right_inv := fun x => by
      show squeeze u s (squeeze u s⁻¹ x) = x
      rw [squeeze_comp hu, mul_inv_cancel₀ hs, squeeze_one] }

@[simp] theorem squeezeEquiv_apply {u : E3} (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) (x : E3) :
    squeezeEquiv hu hs x = squeeze u s x := rfl

theorem squeezed_eq_image {u : E3} (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) (S : Finset E3) :
    squeezed S u s = S.image (squeezeEquiv hu hs) := by
  rfl

/-! ## Transport of faces by linear equivalences -/

theorem mem_faces {S T : Finset E3} : T ∈ faces S ↔ IsFace S T := by
  classical
  unfold faces
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem isFace_image (L : E3 ≃ₗ[ℝ] E3) {S T : Finset E3} (h : IsFace S T) :
    IsFace (S.image L) (T.image L) := by
  classical
  obtain ⟨hTS, hcard, n, c, hon, hlt⟩ := h
  let n' : E3 := LinearMap.adjoint (L.symm : E3 →ₗ[ℝ] E3) n
  have key : ∀ p : E3, inner ℝ n' (L p) = inner ℝ n p := by
    intro p
    rw [LinearMap.adjoint_inner_left]
    simp
  refine ⟨Finset.image_subset_image hTS, ?_, n', c, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ L.injective, hcard]
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
    rw [key]; exact hon p hp
  · intro y hy hyT
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
    have hpT : p ∉ T := fun h => hyT (Finset.mem_image_of_mem _ h)
    rw [key]; exact hlt p hp hpT

theorem image_image_symm (L : E3 ≃ₗ[ℝ] E3) (A : Finset E3) :
    (A.image L).image L.symm = A := by
  classical
  rw [Finset.image_image]
  have : (L.symm ∘ L : E3 → E3) = id := by funext x; simp
  rw [this, Finset.image_id]

theorem image_symm_image (L : E3 ≃ₗ[ℝ] E3) (A : Finset E3) :
    (A.image L.symm).image L = A := by
  simpa using image_image_symm L.symm A

theorem isFace_image_iff (L : E3 ≃ₗ[ℝ] E3) {S T : Finset E3} :
    IsFace (S.image L) (T.image L) ↔ IsFace S T := by
  constructor
  · intro h
    have := isFace_image L.symm h
    rwa [image_image_symm, image_image_symm] at this
  · exact isFace_image L

theorem faces_image (L : E3 ≃ₗ[ℝ] E3) (S : Finset E3) :
    faces (S.image L) = (faces S).image (fun T => T.image L) := by
  classical
  ext T'
  rw [mem_faces, Finset.mem_image]
  constructor
  · intro h
    refine ⟨T'.image L.symm, ?_, image_symm_image L T'⟩
    rw [mem_faces, ← isFace_image_iff L, image_symm_image]
    exact h
  · rintro ⟨T, hT, rfl⟩
    exact isFace_image L (mem_faces.1 hT)

theorem convexHull_image (L : E3 ≃ₗ[ℝ] E3) (A : Finset E3) :
    convexHull ℝ ((A.image L : Finset E3) : Set E3) = L '' convexHull ℝ (A : Set E3) := by
  classical
  rw [Finset.coe_image]
  exact ((L : E3 →ₗ[ℝ] E3).image_convexHull (A : Set E3)).symm

theorem isTriangulatedPolytope_image (L : E3 ≃ₗ[ℝ] E3) {S : Finset E3}
    (h : IsTriangulatedPolytope S) : IsTriangulatedPolytope (S.image L) := by
  classical
  obtain ⟨hext, hint, hfr⟩ := h
  let H : E3 ≃ₜ E3 := L.toContinuousLinearEquiv.toHomeomorph
  have hH : ∀ x, H x = L x := fun x => rfl
  have himg : convexHull ℝ ((S.image L : Finset E3) : Set E3) = H '' convexHull ℝ (S : Set E3) := by
    rw [convexHull_image]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    rw [convexHull_image, ← image_extremePoints]
    exact ⟨q, hext q hq, rfl⟩
  · rw [himg, ← H.image_interior]
    exact hint.image _
  · intro x hx
    rw [himg, ← H.image_frontier] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨T, hT, hyT⟩ := hfr y hy
    refine ⟨T.image L, isFace_image L hT, ?_⟩
    rw [convexHull_image]
    exact ⟨y, hyT, rfl⟩

theorem isTriangulatedPolytope_image_iff (L : E3 ≃ₗ[ℝ] E3) {S : Finset E3} :
    IsTriangulatedPolytope (S.image L) ↔ IsTriangulatedPolytope S := by
  constructor
  · intro h
    have := isTriangulatedPolytope_image L.symm h
    rwa [image_image_symm] at this
  · exact isTriangulatedPolytope_image L

/-- Squeezing preserves being a triangulated polytope. -/
theorem isTriangulatedPolytope_squeezed {S : Finset E3} (hS : IsTriangulatedPolytope S)
    {u : E3} (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) : IsTriangulatedPolytope (squeezed S u s) := by
  rw [squeezed_eq_image hu hs]
  exact isTriangulatedPolytope_image _ hS

/-- The faces of a squeezed polytope are the squeezed faces. -/
theorem faces_squeezed_eq (S : Finset E3) {u : E3} (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) :
    faces (squeezed S u s) = (faces S).image (fun T => T.image (squeezeEquiv hu hs)) := by
  rw [squeezed_eq_image hu hs]
  exact faces_image _ S

end AllAxes
end FlatDurer
