module

public import FaceCorrugationExact
public import MaximalExteriorCore
public import SeparationSequence
public import MaximalNoncollision
public import MaximalPreparation
public import ConicalState
public import VertexConical
public import PositivePreparation
public import TubeCommit

@[expose] public section

noncomputable section
open scoped BigOperators RealInnerProductSpace
open Set Metric Topology Geometry Filter
namespace PL
section FaceStepData

/-- Bound for `maxActiveMarks` after one face step (§13, Step 1). It depends only on the
dimensions and on the previous bound: `stripBound` counts the affine pieces which Lemma 1 can
make meet at one point. -/
def faceStep_markStepBound (n N : ℕ) (m_in : ℕ) : ℕ := stripBound n N m_in

/-- **Lemma A (§7) for a positive-dimensional face with cofaces**: the
longitudinal bound (33) and the conical form (34) of the exterior maps on all
the cofaces. For a maximal face (33) is enough; that case is proved in
`MaximalPreparation.lean`. The case of a vertex is proved in `VertexConical.lean`,
this case in `PositivePreparation.lean`. -/
theorem faceStep_conical_preparation_positive {n N : ℕ} (hcodim : n < N)
    (m_in : ℕ) (ζ η_prep : ℝ) (hζ : 0 < ζ) (hη_prep : 0 < η_prep)
    (amp : ℝ → ℝ) (hamp : ∀ g, 0 < g → 0 < amp g) :
    ∃ η_in : ℝ, 0 < η_in ∧
      ∀ (X : Polyhedron n) (st : SkeletonState X N)
        (τ : Finset (PL.𝔼 X.m))
        (hτ_face : τ ∈ X.K.faces), 2 ≤ τ.card →
        st.maxActiveMarks ≤ m_in → st.η₀ ≤ η_in →
        τ ∉ st.S →
        (∀ η : Finset (PL.𝔼 X.m), η ⊂ τ → η ∈ X.K.faces → η ∈ st.S) →
        (∃ σ ∈ X.K.faces, τ ⊂ σ) →
        ∀ (tol : ℝ), 0 < tol →
          ∃ prep : ConicalFaceState X st τ hτ_face ζ amp tol, prep.OpenForm ∧
            prep.state.maxActiveMarks ≤ m_in ∧ prep.state.η₀ ≤ η_prep := by
  exact positive_conical_preparation hcodim m_in ζ η_prep hζ hη_prep amp hamp

/-- **Lemma A (§7) for a face with cofaces.** -/
theorem faceStep_conical_preparation {n N : ℕ} (hcodim : n < N)
    (m_in : ℕ) (ζ η_prep : ℝ) (hζ : 0 < ζ) (hη_prep : 0 < η_prep)
    (amp : ℝ → ℝ) (hamp : ∀ g, 0 < g → 0 < amp g) :
    ∃ η_in : ℝ, 0 < η_in ∧
      ∀ (X : Polyhedron n) (st : SkeletonState X N)
        (τ : Finset (PL.𝔼 X.m))
        (hτ_face : τ ∈ X.K.faces),
        st.maxActiveMarks ≤ m_in → st.η₀ ≤ η_in →
        τ ∉ st.S →
        (∀ η : Finset (PL.𝔼 X.m), η ⊂ τ → η ∈ X.K.faces → η ∈ st.S) →
        (∃ σ ∈ X.K.faces, τ ⊂ σ) →
        ∀ (tol : ℝ), 0 < tol →
          ∃ prep : ConicalFaceState X st τ hτ_face ζ amp tol, prep.OpenForm ∧
            prep.state.maxActiveMarks ≤ m_in ∧ prep.state.η₀ ≤ η_prep := by
  obtain ⟨η₁,hη₁,h1⟩ := vertex_conical_preparation hcodim m_in ζ η_prep hζ hη_prep amp hamp
  obtain ⟨η₂,hη₂,h2⟩ :=
    faceStep_conical_preparation_positive hcodim m_in ζ η_prep hζ hη_prep amp hamp
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,fun X st τ hτ hm hη hS hbdry hco tol htol => ?_⟩
  have hpos : 0 < τ.card := (X.K.nonempty_of_mem_faces hτ).card_pos
  rcases Nat.lt_or_ge τ.card 2 with hc | hc
  · exact h1 X st τ hτ (by omega) hm (hη.trans (min_le_left _ _)) hS tol htol
  · exact h2 X st τ hτ hc hm (hη.trans (min_le_right _ _)) hS hbdry hco tol htol
/- Lemma B (relative face restriction) is proved in FaceFold.lean. -/

/-- **Lemma C (§§9–12)**, proved in `TubeCommit.lean`: the strip transition along the face, the
restoration of the contacts on the cofaces, and §12 compactness local injectivity / embedding
preservation, producing the updated `SkeletonState` with `S' = insert τ S`,
`maxActiveMarks ≤ faceStep_markStepBound n N m_in`, and `st'.η₀ ≤ η_out`. -/
theorem faceStep_mollified_strip_and_injectivity {n N : ℕ} (hcodim : n < N)
    (m_in : ℕ) (η_out : ℝ) (hη_out : 0 < η_out) :
    ∃ (ζ η_prep : ℝ) (amp : ℝ → ℝ), 0 < ζ ∧ 0 < η_prep ∧ (∀ g, 0 < g → 0 < amp g) ∧
      ∀ (X : Polyhedron n) (st₀ : SkeletonState X N)
        (τ : Finset (PL.𝔼 X.m))
        (hτ_face : τ ∈ X.K.faces) (hτ_notS : τ ∉ st₀.S)
        (hτ_bdry : ∀ η : Finset (PL.𝔼 X.m), η ⊂ τ → η ∈ X.K.faces → η ∈ st₀.S)
        (hcoface : ∃ σ ∈ X.K.faces, τ ⊂ σ)
        {tol₁ tol₂ : ℝ} (prep : ConicalFaceState X st₀ τ hτ_face ζ amp tol₁),
        prep.state.maxActiveMarks ≤ m_in → prep.state.η₀ ≤ η_prep →
        prep.OpenForm → StripExtensionData X prep.state τ tol₂ →
        ∀ (tol₃ : ℝ), 0 < tol₃ →
          ∃ st' : SkeletonState X N,
            st'.S = insert τ prep.state.S ∧
            st'.maxActiveMarks ≤ faceStep_markStepBound n N m_in ∧
            st'.η₀ ≤ η_out ∧
            ‖st'.P - prep.state.P‖ < tol₃ ∧
            (IsEmbedding prep.state.P → IsEmbedding st'.P) := by
  obtain ⟨ζ,η_prep,amp,hζ,hη,hamp,hrun⟩ := strip_transition hcodim m_in η_out hη_out
  exact ⟨ζ,η_prep,amp,hζ,hη,hamp,fun X st₀ τ hτ hS hb hc _ _ prep hm hp hP _ tol₃ htol₃ =>
    hrun X st₀ τ hτ hS hb hc prep hm hp hP tol₃ htol₃⟩

/-- **Separation part of Lemma D (§13)**, proved in `MaximalNoncollision.lean`.
The rigid approximations of the fixed reserve can be chosen with controlled
slopes near every old admissible point, so that no sequence of distinct pairs
with a common limit collides under the joined replacement. -/
theorem faceStep_top_simplex_noncolliding_sequence {n N : ℕ} (hcodim : n < N)
    (m_in : ℕ) (η_out : ℝ) (hη_out : 0 < η_out) :
    ∃ (ζ η_prep : ℝ), 0 < ζ ∧ 0 < η_prep ∧ η_prep ≤ η_out ∧
      ∀ (X : Polyhedron n) (st₀ : SkeletonState X N)
        (τ : Finset (PL.𝔼 X.m))
        (hτ_face : τ ∈ X.K.faces) (hτ_notS : τ ∉ st₀.S) (hτ_card : 2 ≤ τ.card)
        (hτ_bdry : ∀ η : Finset (PL.𝔼 X.m), η ⊂ τ → η ∈ X.K.faces → η ∈ st₀.S)
        (hmax : ∀ σ ∈ X.K.faces, τ ⊆ σ → σ = τ)
        {tol₁ : ℝ} (prep : PreparedFaceState X st₀ τ hτ_face ζ tol₁),
        prep.state.maxActiveMarks ≤ m_in → prep.state.η₀ ≤ η_prep →
        ∃ f : MaximalExteriorFamily ⟨τ,hτ_face⟩ prep.state,
          ∃ a : ∀ k : ℕ, f.Approx (1/((k:ℝ)+1)),
          ∃ W : ℕ → PL.𝔼 n → PL.𝔼 N,
          (∀ k (J : MarkedJoin
            (fun i : prep.state.faceMarks ⟨τ,hτ_face⟩ => X.chart ⟨τ,hτ_face⟩
              (prep.state.marks i.val).p)
            (fun i : prep.state.faceMarks ⟨τ,hτ_face⟩ => (prep.state.marks i.val).q)
            (a k).U),
            J.y ∈ f.D → J.point ∈ X.chart ⟨τ,hτ_face⟩ '' simplex τ →
              W k J.point = J.image) ∧
          (∀ (k : ℕ → ℕ), Tendsto k atTop atTop →
            ∀ (u v : ℕ → X) (z : X), Tendsto u atTop (𝓝 z) → Tendsto v atTop (𝓝 z) →
            (∀ i, u i ≠ v i ∧
              faceReplacement prep.state.P ⟨τ,hτ_face⟩ (W (k i)) (u i) =
              faceReplacement prep.state.P ⟨τ,hτ_face⟩ (W (k i)) (v i)) → False) := by
  exact maximal_noncolliding_sequence hcodim m_in η_out hη_out

/-- The uniform injectivity cover follows from the sequential noncollision
obligation, without an a priori choice of its radius. -/
theorem faceStep_top_simplex_separating_approximation {n N : ℕ} (hcodim : n < N)
    (m_in : ℕ) (η_out : ℝ) (hη_out : 0 < η_out) :
    ∃ (ζ η_prep : ℝ), 0 < ζ ∧ 0 < η_prep ∧ η_prep ≤ η_out ∧
      ∀ (X : Polyhedron n) (st₀ : SkeletonState X N)
        (τ : Finset (PL.𝔼 X.m))
        (hτ_face : τ ∈ X.K.faces) (hτ_notS : τ ∉ st₀.S) (hτ_card : 2 ≤ τ.card)
        (hτ_bdry : ∀ η : Finset (PL.𝔼 X.m), η ⊂ τ → η ∈ X.K.faces → η ∈ st₀.S)
        (hmax : ∀ σ ∈ X.K.faces, τ ⊆ σ → σ = τ)
        {tol₁ : ℝ} (prep : PreparedFaceState X st₀ τ hτ_face ζ tol₁),
        prep.state.maxActiveMarks ≤ m_in → prep.state.η₀ ≤ η_prep →
        ∃ f : MaximalExteriorFamily ⟨τ,hτ_face⟩ prep.state, ∃ O : X → Set X,
          (∀ x, IsOpen (O x)) ∧ (∀ x, x ∈ O x) ∧
          (∀ x, (O x).InjOn prep.state.P) ∧
          ∀ δ : ℝ, 0 < δ → ∃ a : f.Approx δ, a.Separates O := by
  obtain ⟨ζ,η,hζ,hη,hηout,hrun⟩ :=
    faceStep_top_simplex_noncolliding_sequence hcodim m_in η_out hη_out
  refine ⟨ζ,η,hζ,hη,hηout,?_⟩
  intro X st τ hτ hnot hcard hbdry hmax tol prep hm hp
  obtain ⟨f,a,W,hW,hno⟩ := hrun X st τ hτ hnot hcard hbdry hmax prep hm hp
  obtain ⟨O,hopen,hself,hold,hr⟩ := f.separation_from_sequence a W hW hno
  exact ⟨f,O,hopen,hself,hold,hr⟩

/-- Lemma D geometry obtained from the remaining separation choice. -/
theorem faceStep_top_simplex_joined_geometry {n N : ℕ} (hcodim : n < N)
    (m_in : ℕ) (η_out : ℝ) (hη_out : 0 < η_out) :
    ∃ (ζ η_prep : ℝ), 0 < ζ ∧ 0 < η_prep ∧ η_prep ≤ η_out ∧
      ∀ (X : Polyhedron n) (st₀ : SkeletonState X N)
        (τ : Finset (PL.𝔼 X.m))
        (hτ_face : τ ∈ X.K.faces) (hτ_notS : τ ∉ st₀.S) (hτ_card : 2 ≤ τ.card)
        (hτ_bdry : ∀ η : Finset (PL.𝔼 X.m), η ⊂ τ → η ∈ X.K.faces → η ∈ st₀.S)
        (hmax : ∀ σ ∈ X.K.faces, τ ⊆ σ → σ = τ)
        {tol₁ : ℝ} (prep : PreparedFaceState X st₀ τ hτ_face ζ tol₁),
        prep.state.maxActiveMarks ≤ m_in → prep.state.η₀ ≤ η_prep →
        ∃ O : X → Set X,
          (∀ x, IsOpen (O x)) ∧ (∀ x, x ∈ O x) ∧
          (∀ x, (O x).InjOn prep.state.P) ∧
          ∀ δ : ℝ, 0 < δ → Nonempty (MaximalExteriorCandidate ⟨τ,hτ_face⟩ prep.state O δ) := by
  obtain ⟨ζ,η,hζ,hη,hηout,hrun⟩ := faceStep_top_simplex_separating_approximation hcodim m_in η_out hη_out
  refine ⟨ζ,η,hζ,hη,hηout,?_⟩
  intro X st τ hτ hnot hcard hbdry hmax tol prep hm hp
  obtain ⟨f,O,hopen,hself,hold,hr⟩ := hrun X st τ hτ hnot hcard hbdry hmax prep hm hp
  refine ⟨O,hopen,hself,hold,?_⟩
  intro δ hδ
  obtain ⟨a,ha⟩ := hr δ hδ
  exact ⟨a.toCandidate O ha⟩

/-- The D state update is proved from the explicit geometric candidate,
without requiring any new mark or increase in the differential tolerance. -/
theorem faceStep_top_simplex_hyperplanes {n N : ℕ} (hcodim : n < N)
    (m_in : ℕ) (η_out : ℝ) (hη_out : 0 < η_out) :
    ∃ (ζ η_prep : ℝ), 0 < ζ ∧ 0 < η_prep ∧
      ∀ (X : Polyhedron n) (st₀ : SkeletonState X N)
        (τ : Finset (PL.𝔼 X.m))
        (hτ_face : τ ∈ X.K.faces) (hτ_notS : τ ∉ st₀.S) (hτ_card : 2 ≤ τ.card)
        (hτ_bdry : ∀ η : Finset (PL.𝔼 X.m), η ⊂ τ → η ∈ X.K.faces → η ∈ st₀.S)
        (hmax : ∀ σ ∈ X.K.faces, τ ⊆ σ → σ = τ)
        {tol₁ : ℝ} (prep : PreparedFaceState X st₀ τ hτ_face ζ tol₁),
        prep.state.maxActiveMarks ≤ m_in → prep.state.η₀ ≤ η_prep →
        ∀ (tol₂ : ℝ), 0 < tol₂ →
          ∃ st' : SkeletonState X N,
            st'.S = insert τ prep.state.S ∧
            st'.maxActiveMarks ≤ faceStep_markStepBound n N m_in ∧
            st'.η₀ ≤ η_out ∧
            ‖st'.P - prep.state.P‖ < tol₂ ∧
            (IsEmbedding prep.state.P → IsEmbedding st'.P) := by
  obtain ⟨ζ, η_prep, hζ, hη_prep, hη_prep_le, hrun⟩ :=
    faceStep_top_simplex_joined_geometry hcodim m_in η_out hη_out
  refine ⟨ζ,η_prep,hζ,hη_prep,?_⟩
  intro X st₀ τ hτ hτnot hcard hbdry hmax tol₁ prep hm hη tol₂ htol₂
  obtain ⟨O,hopen,hself,hold,hcand⟩ :=
    hrun X st₀ τ hτ hτnot hcard hbdry hmax prep hm hη
  have hnot : τ ∉ prep.state.S := by rwa [prep.same_S]
  have hbdry' : ∀ ω, ω ⊂ τ → ω ∈ X.K.faces → ω ∈ prep.state.S := by
    simpa [prep.same_S] using hbdry
  obtain ⟨st',hs,hm',hη',hd,he⟩ :=
    maximal_commit_of_exterior_candidates hcodim.le τ hτ prep.state hnot hmax hbdry'
      O hopen hself hold hcand tol₂ htol₂
  exact ⟨st',hs,hm'.le.trans (hm.trans (Nat.le_add_right _ _)),hη'.le.trans (hη.trans hη_prep_le),hd,he⟩

/-!
## Assembly of the single-face transition
-/

/-- Concrete single-face transition `SkeletonState X N → SkeletonState X N` with §13
backward tolerance selection: for any `m_in` and `η_out > 0`, produces `η_in > 0`
such that any minimal unprocessed face `τ ∈ X.K.faces \ st.S` can be inserted within
tolerance `tol > 0`. -/
theorem faceStep_addFace {n N : ℕ} (hcodim : n < N)
    (m_in : ℕ) (η_out : ℝ) (hη_out : 0 < η_out) :
    ∃ η_in : ℝ, 0 < η_in ∧
      ∀ (X : Polyhedron n) (st : SkeletonState X N) (τ : Finset (PL.𝔼 X.m)),
        st.maxActiveMarks ≤ m_in → st.η₀ ≤ η_in →
        τ ∈ X.K.faces → τ ∉ st.S →
        (∀ η : Finset (PL.𝔼 X.m), η ⊂ τ → η ∈ X.K.faces → η ∈ st.S) →
        ∀ (tol : ℝ), 0 < tol →
          ∃ st' : SkeletonState X N,
            st'.S = insert τ st.S ∧
            st'.maxActiveMarks ≤ faceStep_markStepBound n N m_in ∧
            st'.η₀ ≤ η_out ∧
            ‖st'.P - st.P‖ < tol ∧
            (IsEmbedding st.P → IsEmbedding st'.P) := by
  obtain ⟨ζ_C, η_prep_C, amp, hζ_C, hη_prep_C, hamp, hrun_C⟩ :=
    faceStep_mollified_strip_and_injectivity hcodim m_in η_out hη_out
  obtain ⟨ζ_D, η_prep_D, hζ_D, hη_prep_D, hrun_D⟩ :=
    faceStep_top_simplex_hyperplanes hcodim m_in η_out hη_out
  obtain ⟨η_in_C, hη_in_C, hprep_C⟩ :=
    faceStep_conical_preparation hcodim m_in ζ_C η_prep_C hζ_C hη_prep_C amp hamp
  obtain ⟨η_in_D, hη_in_D, hprep_D⟩ :=
    maximal_face_preparation hcodim m_in ζ_D η_prep_D hζ_D hη_prep_D
  let η_in : ℝ := min η_out (min η_in_C η_in_D)
  have hη_in_pos : 0 < η_in := lt_min hη_out (lt_min hη_in_C hη_in_D)
  refine ⟨η_in, hη_in_pos, fun X st τ hm hη hτ_face hτ_notS hτ_bdry tol htol ↦ ?_⟩
  have hτ_pos : 0 < τ.card := (X.K.nonempty_of_mem_faces hτ_face).card_pos
  by_cases hcoface : ∃ σ ∈ X.K.faces, τ ⊂ σ
  · -- Case A: non-maximal face `τ` (including non-isolated vertices, §§7–12).
    have hηC : st.η₀ ≤ η_in_C := hη.trans ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨prep, hpo, hpm, hpη⟩ :=
      hprep_C X st τ hτ_face hm hηC hτ_notS hτ_bdry hcoface (tol / 2) (by linarith)
    obtain ⟨strip⟩ := faceStep_lemma3_extension hcodim X st τ hτ_face hτ_notS hτ_bdry
      hcoface prep.toPreparedFaceState (tol / 4) (by linarith)
    obtain ⟨st', hS', hm', hη', hclose', hemb'⟩ :=
      hrun_C X st τ hτ_face hτ_notS hτ_bdry hcoface prep hpm hpη hpo strip (tol / 2) (by linarith)
    refine ⟨st', by rw [hS', prep.same_S], hm', hη', ?_, fun h ↦ hemb' (prep.preserve_emb h)⟩
    calc ‖st'.P - st.P‖
        = ‖(st'.P - prep.state.P) + (prep.state.P - st.P)‖ := by congr 1; abel
      _ ≤ ‖st'.P - prep.state.P‖ + ‖prep.state.P - st.P‖ := norm_add_le _ _
      _ < tol / 2 + tol / 2 := add_lt_add hclose' prep.close
      _ = tol := by ring
  · -- Case B: maximal face `τ` (§13).
    have hmax : ∀ σ ∈ X.K.faces, τ ⊆ σ → σ = τ := by
      intro σ hσ hsub
      by_contra hne
      exact hcoface ⟨σ, hσ, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hne h.symm⟩⟩
    by_cases hcard1 : τ.card = 1
    · -- Isolated 0-simplex: proved completely with zero `sorry`s.
      obtain ⟨st', hS', hm', hη', hclose', hemb'⟩ :=
        faceStep_isolated_vertex hcodim X st τ hτ_face hcard1 hmax tol htol
      refine ⟨st', hS', hm'.trans (hm.trans (Nat.le_add_right _ _)),
        hη'.trans (hη.trans (min_le_left _ _)), hclose', hemb'⟩
    · have hcard2 : 2 ≤ τ.card := by omega
      have hηD : st.η₀ ≤ η_in_D := hη.trans ((min_le_right _ _).trans (min_le_right _ _))
      obtain ⟨prep, hpm, hpη⟩ :=
        hprep_D X st τ hτ_face hm hηD hτ_notS hτ_bdry hmax hcard2 (tol / 2) (by linarith)
      obtain ⟨st', hS', hm', hη', hclose', hemb'⟩ :=
        hrun_D X st τ hτ_face hτ_notS hcard2 hτ_bdry hmax prep hpm hpη (tol / 2) (by linarith)
      refine ⟨st', by rw [hS', prep.same_S], hm', hη', ?_, fun h ↦ hemb' (prep.preserve_emb h)⟩
      calc ‖st'.P - st.P‖
          = ‖(st'.P - prep.state.P) + (prep.state.P - st.P)‖ := by congr 1; abel
        _ ≤ ‖st'.P - prep.state.P‖ + ‖prep.state.P - st.P‖ := norm_add_le _ _
        _ < tol / 2 + tol / 2 := add_lt_add hclose' prep.close
        _ = tol := by ring

end FaceStepData

end PL
