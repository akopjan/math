module

public import FlatDurer.Forest.Main
public import FlatDurer.AllAxes.Construction
public import FlatDurer.AllAxes.VertexCount
public import FlatDurer.AllAxes.FaceCount
public import FlatDurer.AllAxes.Rational

public section

/-!
# AllAxes: assembly of `oneSolidAllAxes`

From the construction obligations (`Construction.lean`) and the general statements (`Interfaces.lean`):

1. `axSolid` is a triangulated polytope; squeezing is a linear equivalence, so every squeezed copy
   is one, with faces the squeezed faces (`Linear.lean`).
2. Connected developments exist (face adjacency, transported by the squeeze).
3. No net: in a connected development of the squeezed faces, the protected region of the axis
   contains a cell connected by itself (edge counting); its hinges give a rim forest; the forest has
   a robust witness; the squeezed cell is a good cell map; the robust analysis gives an overlap.
-/

namespace FlatDurer
namespace AllAxes

open Set

section transport
variable (L : E3 ≃ₗ[ℝ] E3)

theorem mem_image_equiv {A : Finset E3} {p : E3} : L p ∈ A.image L ↔ p ∈ A := by
  classical
  constructor
  · intro h
    obtain ⟨a, ha, hap⟩ := Finset.mem_image.1 h
    rwa [← L.injective hap]
  · exact Finset.mem_image_of_mem _

theorem image_equiv_injective : Function.Injective (fun A : Finset E3 => A.image L) := by
  intro A B h
  have := congrArg (fun C : Finset E3 => C.image L.symm) h
  simpa [image_image_symm] using this

theorem shareEdge_image {A B : Finset E3} (h : ShareEdge A B) : ShareEdge (A.image L) (B.image L) := by
  obtain ⟨p, q, hpq, hpA, hqA, hpB, hqB⟩ := h
  exact ⟨L p, L q, fun h' => hpq (L.injective h'), (mem_image_equiv L).2 hpA,
    (mem_image_equiv L).2 hqA, (mem_image_equiv L).2 hpB, (mem_image_equiv L).2 hqB⟩

end transport

/-- The squeezed copy is a triangulated polytope with no net, for every axis and factor. -/
theorem axSolid_squeezed {u : E3} (hu : ‖u‖ = 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    IsTriangulatedPolytope (squeezed axSolid u s) ∧ HasNoNet (faces (squeezed axSolid u s)) := by
  classical
  have hs : s ≠ 0 := hs0.ne'
  refine ⟨isTriangulatedPolytope_squeezed axSolid_isTriangulatedPolytope hu hs, ?_⟩
  set L := squeezeEquiv hu hs with hL
  have hfaces : faces (squeezed axSolid u s) = axFaces.image (fun T => T.image L) := by
    rw [faces_squeezed_eq axSolid hu hs, faces_axSolid]
  rw [hfaces]
  set F' := axFaces.image (fun T => T.image L) with hF'
  refine ⟨?_, ?_⟩
  · -- connected developments exist
    apply exists_connected_development_of_adjacent
    · intro T hT
      obtain ⟨T₀, hT₀, rfl⟩ := Finset.mem_image.1 hT
      rw [Finset.card_image_of_injective _ L.injective]
      exact axFaces_card T₀ hT₀
    · intro A hA B hB
      obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.1 hA
      obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.1 hB
      refine Relation.ReflTransGen.lift (fun T : Finset E3 => T.image L) ?_ _ _
        (ax_adjacent A₀ hA₀ B₀ hB₀)
      rintro X Y ⟨hX, hY, hXY⟩
      exact ⟨Finset.mem_image_of_mem _ hX, Finset.mem_image_of_mem _ hY, shareEdge_image L hXY⟩
  · -- no net
    rintro φ ⟨hdev, hcon, hnov⟩
    obtain ⟨X, hXmem, hXdisj, ⟨T₀, hT₀, hT₀out⟩, hgood, E, hEcard, hcross, htwo⟩ := ax_protected hu
    -- the squeezed cells
    let q : Fin 10 → ℕ → E3 := fun k t => L (cellPoint (X k) t)
    let cell : Fin 10 → Finset (Finset E3) := fun k => genCellFaces (q k)
    have hcell : ∀ k, cell k = (genCellFaces (cellPoint (X k))).image (fun T => T.image L) := by
      intro k
      exact (genCellFaces_image L (cellPoint (X k))).symm
    have hsub : ∀ k, cell k ⊆ F' := by
      intro k
      rw [hcell k]
      exact Finset.image_subset_image (cellFaces_sub (X k) (hXmem k))
    have hdisj : ∀ k l, k ≠ l → Disjoint (cell k) (cell l) := by
      intro k l hkl
      rw [hcell k, hcell l]
      exact (Finset.disjoint_image (image_equiv_injective L)).2 (hXdisj k l hkl)
    have hout : ∃ T ∈ F', ∀ k, T ∉ cell k := by
      refine ⟨T₀.image L, Finset.mem_image_of_mem _ hT₀, fun k hk => ?_⟩
      rw [hcell k] at hk
      obtain ⟨T₁, hT₁, hT₁eq⟩ := Finset.mem_image.1 hk
      exact hT₀out k (image_equiv_injective L hT₁eq ▸ hT₁)
    have hEcard' : (E.image (fun e => e.image L)).card < 2 * 10 := by
      rw [Finset.card_image_of_injective _ (image_equiv_injective L)]; exact hEcard
    have hcross' : ∀ k, ∀ A ∈ cell k, ∀ B ∈ F', B ∉ cell k → ∀ p q, p ≠ q → p ∈ A → q ∈ A →
        p ∈ B → q ∈ B → ({p, q} : Finset E3) ∈ E.image (fun e => e.image L) := by
      intro k A hA B hB hBk p p' hpp' hpA hp'A hpB hp'B
      rw [hcell k] at hA hBk
      obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.1 hA
      obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.1 hB
      have hB₀k : B₀ ∉ genCellFaces (cellPoint (X k)) := fun h => hBk (Finset.mem_image_of_mem _ h)
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hpA
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hp'A
      have haB := (mem_image_equiv L).1 hpB
      have hbB := (mem_image_equiv L).1 hp'B
      have hab : a ≠ b := fun h => hpp' (by rw [h])
      have := hcross k A₀ hA₀ B₀ hB₀ hB₀k a b hab ha hb haB hbB
      refine Finset.mem_image.2 ⟨{a, b}, this, ?_⟩
      simp [Finset.image_insert]
    have htwo' : ∀ e ∈ E.image (fun e => e.image L), (F'.filter fun T => e ⊆ T).card ≤ 2 := by
      intro e he
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 he
      have : F'.filter (fun T => e₀.image L ⊆ T) =
          (axFaces.filter fun T => e₀ ⊆ T).image (fun T => T.image L) := by
        rw [hF', Finset.filter_image]
        congr 1
        ext T
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hT, h⟩
          refine ⟨hT, fun p hp => ?_⟩
          exact (mem_image_equiv L).1 (h (Finset.mem_image_of_mem _ hp))
        · rintro ⟨hT, h⟩
          exact ⟨hT, Finset.image_subset_image h⟩
      rw [this]
      exact (Finset.card_image_le).trans (htwo e₀ he₀)
    obtain ⟨k, hk⟩ := exists_clean_cell hcon cell hsub hdisj hout _ hEcard' hcross' htwo'
    -- the clean cell is a placed template
    set o : E3 := L (cenPt (X k).1.1 (X k).1.2)
    set M : E3 →ₗ[ℝ] E3 := (squeezeLin u s).comp (cellL (X k))
    have hqk : q k = cellPt o M := by
      funext t
      show squeezeLin u s (cellPt (cenPt (X k).1.1 (X k).1.2) (cellL (X k)) t) = cellPt o M t
      rw [cellPt_comp]
      rfl
    have hinj : ∀ i, i < 71 → ∀ j, j < 71 → q k i = q k j → i = j := by
      intro i hi j hj h
      exact ax_cell_inj (X k) (hXmem k) i hi j hj (L.injective h)
    have hFC := facesConnected_of_isConnected_gen (q k) hinj φ hk
    obtain ⟨par, hpar, hhinge⟩ := forest_rimForest_of_connected _ hFC
    have hhinge' : ∀ a b, tIntEdgeB a b = true → ¬ IsParentEdge par a b →
        HingedGen (cellPt o M) φ a b := by
      intro a b hab hnp
      rw [← hqk]
      rcases hhinge a b hab hnp with h | h
      · exact h
      · intro f hf g hg hfg haf hbf hag hbg
        exact h f hf g hg hfg hbf haf hbg hag
    have hdevk : IsDevelopment (genCellFaces (cellPt o M)) φ := by
      intro T hT p hp q' hq'
      rw [← hqk] at hT
      exact hdev T (hsub k hT) p hp q' hq'
    have hov := cell_overlap_of_forest_linear M o (hgood s hs0 hs1 k) φ hdevk par hpar hhinge'
      (template_witness_robust par hpar)
    apply hnov
    obtain ⟨T, hT, T', hT', hne, hint⟩ := hov
    rw [← hqk] at hT hT'
    exact ⟨T, hsub k hT, T', hsub k hT', hne, hint⟩

/-- The number of faces of the polyhedron. -/
theorem faces_axSolid_card : (faces axSolid).card = 548 * 2 ^ 184 + 2 ^ 94 + 8 := by
  rw [faces_axSolid]; exact axFaces_card_eq

/-- **Flat Dürer for every flattening vector** (the Challenge statement). -/
theorem axes_oneSolidAllAxes :
    ∃ S : Finset E3, S.card = 274 * 2 ^ 184 + 2 ^ 93 + 6 ∧ (∀ p ∈ S, ∀ i, ∃ q : ℚ, p i = (q : ℝ)) ∧
      IsTriangulatedPolytope S ∧ (faces S).card = 548 * 2 ^ 184 + 2 ^ 94 + 8 ∧
      ∀ u : E3, ‖u‖ = 1 → ∀ s : ℝ, 0 < s → s ≤ 1 →
        IsTriangulatedPolytope (squeezed S u s) ∧ HasNoNet (faces (squeezed S u s)) :=
  ⟨axSolid, axSolid_card, axSolid_rational, axSolid_isTriangulatedPolytope, faces_axSolid_card,
    fun _ hu _ hs0 hs1 => axSolid_squeezed hu hs0 hs1⟩

end AllAxes

/-- The Challenge statement, in the `FlatDurer` namespace. -/
theorem axes_oneSolidAllAxes :
    ∃ S : Finset E3, S.card = 274 * 2 ^ 184 + 2 ^ 93 + 6 ∧ (∀ p ∈ S, ∀ i, ∃ q : ℚ, p i = (q : ℝ)) ∧
      IsTriangulatedPolytope S ∧ (faces S).card = 548 * 2 ^ 184 + 2 ^ 94 + 8 ∧
      ∀ u : E3, ‖u‖ = 1 → ∀ s : ℝ, 0 < s → s ≤ 1 →
        IsTriangulatedPolytope (squeezed S u s) ∧ HasNoNet (faces (squeezed S u s)) :=
  AllAxes.axes_oneSolidAllAxes

end FlatDurer
