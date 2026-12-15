module

public import AntiDurer.Embedding
public import Mathlib.Topology.Algebra.Affine
public import Mathlib.Topology.Algebra.Module.FiniteDimension

public section

/-!
# Full-dimensional, separated copies in the embedding construction

The extra lemmas in this file prove that the finite convex hull produced by
`Embedding.lean` has nonempty interior when the original hull does, and that
the distinct vertex copies can be chosen pairwise disjoint.
-/

namespace AntiDurerEmbedding

open FlatDurer Set Filter Topology

@[expose] noncomputable def placedLinear (a t : ℝ) : E3 →ₗ[ℝ] E3 :=
  (t • rotateLinear a).comp (squeezeLinear t)

@[simp] theorem placedLinear_apply (a t : ℝ) (x : E3) :
    placedLinear a t x = t • rotate a (squeeze t x) := rfl

@[expose] noncomputable def placedAffine (a t : ℝ) : E3 →ᵃ[ℝ] E3 where
  toFun := placed a t
  linear := placedLinear a t
  map_vadd' p v := by
    change pole a + placedLinear a t (v + p) =
      placedLinear a t v + (pole a + placedLinear a t p)
    rw [map_add]
    abel

@[simp] theorem placedAffine_apply (a t : ℝ) (x : E3) :
    placedAffine a t x = placed a t x := rfl

theorem placedLinear_injective (a : ℝ) {t : ℝ} (ht : 0 < t) :
    Function.Injective (placedLinear a t) := by
  intro x y h
  apply placed_injective a ht
  exact congrArg (fun z : E3 => pole a + z) h

theorem placed_isOpenMap (a : ℝ) {t : ℝ} (ht : 0 < t) : IsOpenMap (placed a t) := by
  change IsOpenMap (placedAffine a t)
  apply AffineMap.isOpenMap_linear_iff.mp
  exact (placedLinear a t).isOpenMap_of_finiteDimensional
    (LinearMap.surjective_of_injective (placedLinear_injective a ht))

/-- Any one full-dimensional original copy makes the new convex hull full-dimensional. -/
theorem copies_has_interior {m : ℕ} (i : Fin m) (V : Finset E3) {t : ℝ} (ht : 0 < t)
    (hV : (interior (convexHull ℝ (V : Set E3))).Nonempty) :
    (interior (convexHull ℝ (copies m V t : Set E3))).Nonempty := by
  classical
  have hsub : placed (i.val : ℝ) t '' (V : Set E3) ⊆ (copies m V t : Set E3) := by
    rintro p ⟨x, hx, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  have hHull : placed (i.val : ℝ) t '' convexHull ℝ (V : Set E3) ⊆
      convexHull ℝ (copies m V t : Set E3) := by
    change (placedAffine (i.val : ℝ) t) '' convexHull ℝ (V : Set E3) ⊆ _
    rw [AffineMap.image_convexHull]
    exact convexHull_mono hsub
  obtain ⟨x, hx⟩ := hV
  refine ⟨placed (i.val : ℝ) t x, interior_mono hHull ?_⟩
  exact (placed_isOpenMap (i.val : ℝ) ht).image_interior_subset _ ⟨x, hx, rfl⟩

@[expose] noncomputable def separationGap (a b t : ℝ) (x y : E3) : ℝ :=
  inner ℝ (pole a) (placed b t y) - inner ℝ (pole a) (placed a t x)

theorem separationGap_zero (a b : ℝ) (x y : E3) :
    separationGap a b 0 x y = inner ℝ (pole a) (pole b) - 1 := by
  simp only [separationGap, placed_zero, pole_inner_self]

theorem separationGap_continuous (a b : ℝ) (x y : E3) :
    Continuous (fun t : ℝ => separationGap a b t x y) := by
  simp [separationGap, inner_three, placed, pole, rotate, north, squeeze]
  fun_prop

theorem eventually_copies_disjoint (m : ℕ) (V : Finset E3) :
    ∀ᶠ t : ℝ in 𝓝 0,
      ∀ i j : Fin m, i ≠ j →
        Disjoint (V.image (placed (i.val : ℝ) t)) (V.image (placed (j.val : ℝ) t)) := by
  classical
  have hall : ∀ᶠ t : ℝ in 𝓝 0,
      ∀ i j : Fin m, ∀ x ∈ V, ∀ y ∈ V, i ≠ j →
        separationGap (i.val : ℝ) (j.val : ℝ) t x y < 0 := by
    simp only [Filter.eventually_all, Filter.eventually_all_finset]
    intro i j x hx y hy hij
    have hab : (i.val : ℝ) ≠ (j.val : ℝ) := by
      intro h
      exact hij (Fin.ext (Nat.cast_inj.mp h))
    have hneg : separationGap (i.val : ℝ) (j.val : ℝ) 0 x y < 0 := by
      rw [separationGap_zero]
      exact sub_neg.mpr (pole_inner_lt_one hab)
    exact (separationGap_continuous (i.val : ℝ) (j.val : ℝ) x y).continuousAt.eventually_lt
      continuousAt_const hneg
  filter_upwards [hall] with t ht
  intro i j hij
  rw [Finset.disjoint_left]
  intro p hpi hpj
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hpi
  obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hpj
  have hneg := ht i j x hx y hy hij
  have hzero : separationGap (i.val : ℝ) (j.val : ℝ) t x y = 0 := by
    unfold separationGap
    rw [heq]
    ring
  rw [hzero] at hneg
  exact (lt_irrefl 0) hneg

/-- Once the cross-copy support inequalities hold, the specified faces survive. -/
theorem faces_of_cross_support
    (m : ℕ) (V : Finset E3) (F : Finset (Finset E3))
    (normal : Finset E3 → E3) (offset : Finset E3 → ℝ)
    (hsub : ∀ f ∈ F, f ⊆ V)
    (hcard : ∀ f ∈ F, f.card = 3)
    (heq : ∀ f ∈ F, ∀ x ∈ f, inner ℝ (normal f) x = offset f)
    (hlt : ∀ f ∈ F, ∀ x ∈ V, x ∉ f → inner ℝ (normal f) x < offset f)
    {t : ℝ} (ht : 0 < t)
    (hc : ∀ i j : Fin m, i ≠ j → ∀ f ∈ F, ∀ x ∈ V,
      inner ℝ (placedNormal (i.val : ℝ) t (normal f)) (placed (j.val : ℝ) t x) <
        placedOffset (i.val : ℝ) t (normal f) (offset f)) :
    ∀ i : Fin m, ∀ f ∈ F,
      IsFace (copies m V t) (f.image (placed (i.val : ℝ) t)) := by
  classical
  intro i f hf
  refine ⟨?_, ?_, placedNormal (i.val : ℝ) t (normal f),
    placedOffset (i.val : ℝ) t (normal f) (offset f), ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_image.mpr ⟨x, hsub f hf hx, rfl⟩⟩
  · rw [Finset.card_image_of_injective _ (placed_injective (i.val : ℝ) ht), hcard f hf]
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    rw [placed_inner, heq f hf x hx]
    rfl
  · intro p hp hpf
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hpj
    by_cases hij : i = j
    · subst j
      have hxf : x ∉ f := by
        intro h
        exact hpf (Finset.mem_image.mpr ⟨x, h, rfl⟩)
      rw [placed_inner]
      dsimp only [placedOffset]
      linarith [mul_lt_mul_of_pos_left (hlt f hf x hx hxf) (sq_pos_of_pos ht)]
    · exact hc i j hij f hf x hx

/-- Replication preserving faces, pairwise separation of the copied vertex sets,
and nonempty interior of the resulting convex hull. -/
theorem replicate_supporting_faces_full
    (m : ℕ) (hm : 0 < m) (V : Finset E3) (F : Finset (Finset E3))
    (normal : Finset E3 → E3) (offset : Finset E3 → ℝ)
    (hV : (interior (convexHull ℝ (V : Set E3))).Nonempty)
    (hsub : ∀ f ∈ F, f ⊆ V)
    (hcard : ∀ f ∈ F, f.card = 3)
    (heq : ∀ f ∈ F, ∀ x ∈ f, inner ℝ (normal f) x = offset f)
    (hlt : ∀ f ∈ F, ∀ x ∈ V, x ∉ f → inner ℝ (normal f) x < offset f)
    (hup : ∀ f ∈ F, 0 < normal f 2) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      (∀ i j : Fin m, i ≠ j →
        Disjoint (V.image (placed (i.val : ℝ) t)) (V.image (placed (j.val : ℝ) t))) ∧
      (interior (convexHull ℝ (copies m V t : Set E3))).Nonempty ∧
      ∀ i : Fin m, ∀ f ∈ F,
        IsFace (copies m V t) (f.image (placed (i.val : ℝ) t)) := by
  have hcross := eventually_cross_support m V F normal offset hup
  have hsep := eventually_copies_disjoint m V
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hone : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hcross' := hcross.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hsep' := hsep.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  obtain ⟨t, ht, ht1, hc, hs⟩ := (hpos.and (hone.and (hcross'.and hsep'))).exists
  exact ⟨t, ht, ht1.le, hs, copies_has_interior ⟨0, hm⟩ V ht hV,
    faces_of_cross_support m V F normal offset hsub hcard heq hlt ht hc⟩

end AntiDurerEmbedding
