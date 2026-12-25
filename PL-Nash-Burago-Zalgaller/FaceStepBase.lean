module

public import MathlibImports
public import SkeletonState

@[expose] public section

/-! Local face-step data and the isolated-vertex transition. -/

noncomputable section
open scoped BigOperators RealInnerProductSpace
open Set Metric Topology Geometry

namespace PL
section FaceStepData

/-- Helper: in `n ≤ N`, there exists an affine isometry `PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N` sending
any prescribed point `x₀` to any prescribed point `y₀`. -/
theorem exists_affineIsometry_at {n N : ℕ} (hle : n ≤ N) (x₀ : PL.𝔼 n) (y₀ : PL.𝔼 N) :
    ∃ A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N, Isometry A ∧ A x₀ = y₀ := by
  let L₀ : (⊥ : Submodule ℝ (PL.𝔼 n)) →ₗᵢ[ℝ] PL.𝔼 N :=
    { toLinearMap := 0
      norm_map' := fun v ↦ by
        have hv : v = 0 := Subtype.ext ((Submodule.mem_bot ℝ).mp v.2)
        simp [hv] }
  obtain ⟨L, _⟩ := linearIsometry_extend hle (⊥ : Submodule ℝ (PL.𝔼 n)) L₀
  let A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N :=
    { toFun := fun x ↦ y₀ + L (x - x₀)
      linear := L.toLinearMap
      map_vadd' := fun x v ↦ by
        simp only [vadd_eq_add, add_sub_assoc, map_add]
        change y₀ + (L v + L (x - x₀)) = L v + (y₀ + L (x - x₀))
        abel }
  refine ⟨A, Isometry.of_dist_eq fun a b ↦ ?_, by simp [A]⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : A a - A b = L (a - b) := by
    change (y₀ + L (a - x₀)) - (y₀ + L (b - x₀)) = L (a - b)
    rw [add_sub_add_left_eq_sub, ← map_sub L, sub_sub_sub_cancel_right]
  rw [hsub, L.norm_map]

/-- Complete zero-`sorry` face step for an isolated (maximal) 0-simplex `τ = {v}` (§13):
since no other face contains `v`, `v ∉ simplex σ` for every unprocessed `σ`, so all §5
invariants transfer directly without moving `st.P`. -/
theorem faceStep_isolated_vertex {n N : ℕ} (hcodim : n < N)
    (X : Polyhedron n) (st : SkeletonState X N)
    (τ : Finset (PL.𝔼 X.m))
    (hτ_face : τ ∈ X.K.faces) (hτ_card : τ.card = 1)
    (hmax : ∀ σ ∈ X.K.faces, τ ⊆ σ → σ = τ)
    (tol : ℝ) (htol : 0 < tol) :
    ∃ st' : SkeletonState X N,
      st'.S = insert τ st.S ∧
      st'.maxActiveMarks ≤ st.maxActiveMarks ∧
      st'.η₀ ≤ st.η₀ ∧
      ‖st'.P - st.P‖ < tol ∧
      (IsEmbedding st.P → IsEmbedding st'.P) := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hτ_card
  have hv_mem : v ∈ simplex ({v} : Finset (PL.𝔼 X.m)) := by simp [simplex]
  have hv_space : v ∈ X.K.space := Set.mem_biUnion hτ_face hv_mem
  have hv_not_other : ∀ σ : X.K.faces, σ.val ≠ {v} → v ∉ simplex σ.val := by
    intro σ hne hvσ
    have hinter : v ∈ simplex ({v} ∩ σ.val) := by
      rw [simplex, Finset.coe_inter]
      exact X.K.inter_subset_convexHull hτ_face σ.2 ⟨hv_mem, hvσ⟩
    have hne_inter : ({v} ∩ σ.val : Finset (PL.𝔼 X.m)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [simplex, hempty] at hinter
    obtain ⟨w, hw⟩ := hne_inter
    have hwv : w = v := Finset.mem_singleton.mp (Finset.mem_inter.mp hw).1
    have hvσ_mem : v ∈ σ.val := hwv ▸ (Finset.mem_inter.mp hw).2
    exact hne (hmax σ.val σ.2 (Finset.singleton_subset_iff.mpr hvσ_mem))
  have oldUnprocessed (σ : X.K.faces) (hσ : σ.val ∉ insert {v} st.S) : σ.val ∉ st.S :=
    fun h ↦ hσ (Finset.mem_insert_of_mem h)
  -- No higher face contains this vertex. It needs no new mark in any future exterior.
  let st' : SkeletonState X N :=
    { st with
      S := insert {v} st.S
      S_sub := fun σ hσ ↦ by
        rcases Finset.mem_insert.mp hσ with rfl | hσ'
        · exact hτ_face
        · exact st.S_sub σ hσ'
      S_down := fun σ hσ η hησ hηf ↦ by
        rcases Finset.mem_insert.mp hσ with hσ_eq | hσ'
        · subst σ
          obtain ⟨y, hy⟩ := X.K.nonempty_of_mem_faces hηf
          have hη_eq : η = {v} := by
            ext x; simp only [Finset.mem_singleton]
            exact ⟨fun hx ↦ Finset.mem_singleton.mp (hησ hx),
              fun hx ↦ by rw [hx, ← Finset.mem_singleton.mp (hησ hy)]; exact hy⟩
          rw [hη_eq]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (st.S_down σ hσ' η hησ hηf)
      S_isom := fun σ hσ s hne ↦ by
        rcases Finset.mem_insert.mp hσ with hσeq | hσ'
        · obtain ⟨A, hAiso, hAeq⟩ :=
            exists_affineIsometry_at hcodim.le (X.chart σ v) (st.P ⟨v, hv_space⟩)
          refine ⟨A, hAiso, fun x hx ↦ ?_⟩
          have hx' : x.val ∈ simplex ({v} : Finset (PL.𝔼 X.m)) := by rw [← hσeq]; exact hx.1
          have hxv : x.val = v := by simpa [simplex] using hx'
          rw [show x = ⟨v, hv_space⟩ from Subtype.ext hxv]
          exact hAeq.symm
        · exact st.S_isom σ hσ' s hne
      marks_in_S := fun i ↦ by
        obtain ⟨σ, hσ, hm⟩ := st.marks_in_S i
        exact ⟨σ, Finset.mem_insert_of_mem hσ, hm⟩
      extDom_open := fun σ h ↦ st.extDom_open σ (oldUnprocessed σ h)
      extAdm_compact := fun σ h ↦ st.extAdm_compact σ (oldUnprocessed σ h)
      extAdm_sub := fun σ h ↦ st.extAdm_sub σ (oldUnprocessed σ h)
      extMap_smooth := fun σ h ↦ st.extMap_smooth σ (oldUnprocessed σ h)
      extMap_strict_short := fun σ h ↦ st.extMap_strict_short σ (oldUnprocessed σ h)
      extMap_imm := fun σ h ↦ st.extMap_imm σ (oldUnprocessed σ h)
      extMap_compat := fun σ₁ σ₂ h₁ h₂ ↦ st.extMap_compat σ₁ σ₂ (oldUnprocessed σ₁ h₁) (oldUnprocessed σ₂ h₂)
      P_eq_extMap := fun σ h ↦ st.P_eq_extMap σ (oldUnprocessed σ h)
      extAdm_eq := fun σ h ↦ st.extAdm_eq σ (oldUnprocessed σ h)
      extAdm_disjoint_S := fun σ hσ x hx hy ω hω ↦ by
        rcases Finset.mem_insert.mp hω with rfl | hω'
        · intro hx'
          have hxv : x = v := by simpa [simplex] using hx'
          have hne : σ.val ≠ {v} := fun h ↦ hσ (h ▸ Finset.mem_insert_self _ _)
          exact hv_not_other σ hne (hxv ▸ hx)
        · exact st.extAdm_disjoint_S σ (oldUnprocessed σ hσ) x hx hy ω hω'
      activeMarks_card_le := fun σ h ↦ st.activeMarks_card_le σ (oldUnprocessed σ h)
      adm_face_trace := fun σ η h ↦ st.adm_face_trace σ η (oldUnprocessed σ h)
      active_in_min_face := fun σ η h ↦ st.active_in_min_face σ η (oldUnprocessed σ h)
      active_in_processed_face := fun σ hσ y hy hact ↦ by
        obtain ⟨ω, hω, hrest⟩ := st.active_in_processed_face σ (oldUnprocessed σ hσ) y hy hact
        exact ⟨ω, Finset.mem_insert_of_mem hω, hrest⟩
      barycenter_strict_adm := fun σ h ↦ st.barycenter_strict_adm σ (oldUnprocessed σ h)
      P_join_repr := fun σ hσ x hx hnotS ↦ st.P_join_repr σ (oldUnprocessed σ hσ) x hx
        (fun ω hω ↦ hnotS ω (Finset.mem_insert_of_mem hω))
      diff_contact_cond := fun σ h ↦ st.diff_contact_cond σ (oldUnprocessed σ h)
      diff_fan_injective := fun σ θ hσ hθ ↦ st.diff_fan_injective σ θ (oldUnprocessed σ hσ) (oldUnprocessed θ hθ)
      diff_fan_bound := fun σ θ hσ hθ ↦ st.diff_fan_bound σ θ (oldUnprocessed σ hσ) (oldUnprocessed θ hθ) }
  exact ⟨st', rfl, le_rfl, le_rfl, by simp [st', htol], id⟩

/-- Prepared state around a face `τ ∈ X.K.faces \ st.S` after §7 preparation:
carries the updated `SkeletonState` (with the same `S`) whose longitudinal derivative
on `τ` has metric defect `≤ ζ²` (Eq. (33)) and which is within `tol` of `st.P`. -/
structure PreparedFaceState {n N : ℕ} (X : Polyhedron n)
    (st : SkeletonState X N) (τ : Finset (PL.𝔼 X.m)) (hτ_face : τ ∈ X.K.faces)
    (ζ tol : ℝ) where
  state : SkeletonState X N (some τ)
  same_S : state.S = st.S
  close : ‖state.P - st.P‖ < tol
  preserve_emb : IsEmbedding st.P → IsEmbedding state.P
  /-- Eq. (33) controls longitudinal vectors, not arbitrary ambient vectors. -/
  defect_bound : ∀ x ∈ state.extAdm ⟨τ, hτ_face⟩, ∀ v : PL.𝔼 n,
    v ∈ (affineSpan ℝ ((X.chart ⟨τ, hτ_face⟩) '' (τ : Set (PL.𝔼 X.m)))).direction →
    ‖v‖ ^ 2 - ‖fderiv ℝ (state.extMap ⟨τ, hτ_face⟩) x v‖ ^ 2 ≤ ζ ^ 2 * ‖v‖ ^ 2

/-- Data extracted from the §8 strip Lemma 1 + wedge Lemma 3 extension on a
non-maximal face `τ` (with `k + 1 < N`): the new exact PL fold `Γ_τ` on `τ`,
its finite hyperplane arrangement, the finite list of new marks on `τ°`,
and uniform closeness to the prepared map on `τ`. -/
structure StripExtensionData {n N : ℕ} (X : Polyhedron n)
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis) (τ : Finset (PL.𝔼 X.m)) (tol : ℝ) where
  /-- New global continuous map on `τ` agreeing with `st.P` on `∂τ`. -/
  foldMap : C(X, PL.𝔼 N)
  fold_close : ‖foldMap - st.P‖ < tol
  /-- New hyperplanes cutting `τ` into affine isometric cells. -/
  newHyperplanes : Finset (PL.𝔼 X.m →ᵃ[ℝ] ℝ)
  /-- The previous PL map on the processed skeleton is fixed. -/
  fold_on_processed : ∀ ω ∈ st.S, ∀ x : X, x.val ∈ simplex ω → foldMap x = st.P x
  /-- The declared hyperplanes really cut the new face into isometric cells. -/
  fold_isom : ∀ (hτ : τ ∈ X.K.faces) (s : newHyperplanes → Bool),
    let C := {x ∈ simplex τ | ∀ h : newHyperplanes, if s h then h.1 x ≤ 0 else 0 ≤ h.1 x}
    C.Nonempty → ∃ A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N, Isometry A ∧
      ∀ x : X, x.val ∈ C → foldMap x = A (X.chart ⟨τ, hτ⟩ x.val)
  /-- New marks extracted from the cut cells on `τ°`. -/
  newMarks : Finset (SkeletonMark X N)
  newMarks_in_tau : ∀ m ∈ newMarks, m.p ∈ simplex τ
  newMarks_image : ∀ m ∈ newMarks, m.q = foldMap ⟨m.p, m.mem_space⟩

/-- The face restriction and its new mark are explicit for a singleton face.
No fold on the adjacent higher-dimensional faces is asserted here. -/
theorem stripExtension_at_vertex {n N : ℕ} (hcodim : n < N)
    (X : Polyhedron n) {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis) (τ : Finset (PL.𝔼 X.m))
    (hτ : τ ∈ X.K.faces) (hcard : τ.card = 1) (tol : ℝ) (htol : 0 < tol) :
    Nonempty (StripExtensionData X st τ tol) := by
  classical
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
  have hmem : v ∈ simplex ({v} : Finset (PL.𝔼 X.m)) := by simp [simplex]
  have hspace : v ∈ X.K.space := Set.mem_biUnion hτ hmem
  let mark : SkeletonMark X N := ⟨v, hspace, st.P ⟨v, hspace⟩⟩
  refine ⟨{ foldMap := st.P
            fold_close := by simp [htol]
            newHyperplanes := ∅
            fold_on_processed := fun _ _ _ _ ↦ rfl
            fold_isom := ?_
            newMarks := {mark}
            newMarks_in_tau := ?_
            newMarks_image := ?_ }⟩
  · intro hτ' s C hne
    obtain ⟨A, hA, hAv⟩ := exists_affineIsometry_at hcodim.le
      (X.chart ⟨{v}, hτ'⟩ v) (st.P ⟨v, hspace⟩)
    refine ⟨A, hA, fun x hx ↦ ?_⟩
    have hxv : x.val = v := by simpa [simplex] using hx.1
    have he : x = ⟨v, hspace⟩ := Subtype.ext hxv
    rw [he]
    exact hAv.symm
  · intro m hm
    have he : m = mark := Finset.mem_singleton.mp hm
    rw [he]
    exact hmem
  · intro m hm
    have he : m = mark := Finset.mem_singleton.mp hm
    rw [he]


end FaceStepData
end PL
